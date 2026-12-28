#include <cuda.h>
#include <array>
#include <vector>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <cstdio>
#include <fstream>
#include <string>
using namespace std;
using U = uint64_t;
void driver(CUresult r, int line) {
  if (r == CUDA_SUCCESS) return;
  const char *s = nullptr;
  cuGetErrorString(r, &s);
  fprintf(stderr, "driver failure at %d (%d) %s\n",line,int(r),s?s:"unknown");
  exit(2);
}
#define OK(call) driver(call,__LINE__)
CUdeviceptr mem(size_t bytes) {
  CUdeviceptr p;
  OK(cuMemAlloc(&p,bytes));
  OK(cuMemsetD8(p,0,bytes));
  return p;
}
struct alignas(64) Arg {
  U data[16]{};
  Arg(U x=0) {data[0]=x;}
  Arg(U base, initializer_list<unsigned> sizes, initializer_list<U> strides={}) {
    data[0]=base;
    int i=0;
    for(unsigned n:sizes) {data[1+i/2]|=U(n)<<(32*(i%2)); ++i;}
    int j=1+(i+1)/2;
    for(U n:strides) data[j++]=n;
  }
};
Arg powerArg(unsigned e) {
  Arg a((U(1)<<e)+(U(1)<<32)); a.data[1]=1+256*(e-1); return a;
}
Arg tma(CUdeviceptr p, bool q, bool v) {
  alignas(64) CUtensorMap map{};
  cuuint64_t dims[]={v?128u:192u,q?256u:16384u,16};
  cuuint64_t strides[]={v?8192u:6144u,v?512u:384u};
  cuuint32_t box[]={64,q?128u:64u,1}, steps[]={1,1,1};
  OK(cuTensorMapEncodeTiled(&map,CU_TENSOR_MAP_DATA_TYPE_BFLOAT16,3,(void*)p,
      dims,strides,box,steps,CU_TENSOR_MAP_INTERLEAVE_NONE,CU_TENSOR_MAP_SWIZZLE_128B,
      CU_TENSOR_MAP_L2_PROMOTION_NONE,CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
  Arg a; memcpy(a.data,&map,sizeof map); return a;
}
template<class T> vector<T> readback(CUdeviceptr p,size_t n) {
  vector<T> a(n); OK(cuMemcpyDtoH(a.data(),p,n*sizeof(T))); return a;
}
unsigned bits(float f) {unsigned x; memcpy(&x,&f,4); return x;}
int main(int argc,char**argv) {
  if(argc!=3) return 2;
  OK(cuInit(0));
  CUdevice device; CUcontext ctx; CUstream stream;
  OK(cuDeviceGet(&device,0));
  char name[256]; OK(cuDeviceGetName(name,sizeof name,device));
  if(!strstr(name,"B300")) {fprintf(stderr,"expected B300, got %s\n",name); return 2;}
  OK(cuDevicePrimaryCtxRetain(&ctx,device)); OK(cuCtxSetCurrent(ctx));
  OK(cuStreamCreate(&stream,CU_STREAM_NON_BLOCKING));
  auto launch=[&](CUfunction fun,int grid,int block,int shared,vector<Arg> args) {
    vector<void*> ptrs; for(auto &arg:args) ptrs.push_back(arg.data);
    OK(cuLaunchKernel(fun,grid,1,1,block,1,1,shared,stream,ptrs.data(),nullptr));
  };
  constexpr int rows=256*16, elems=rows*128;
  auto q=mem(256*6144),k=mem(16384*6144),v=mem(16384*8192)+256;
  auto cq=mem(8),ck=mem(8),count=mem(4),blocks=mem(4),d=mem(4),w=mem(728*128);
  auto partial=mem(9*elems*4),logs=mem(9*rows*4),out=mem(elems*2),lse=mem(rows*4);
  OK(cuMemsetD32(cq+4,256,1)); OK(cuMemsetD32(ck+4,16384,1));
  vector<unsigned char> reference;
  bool good=true;
  for(int variant=1;variant<=2;++variant) {
    printf("using %s\n",argv[variant]);
    const string root=argv[variant];
    auto entry=[&](string stem) {
      ifstream file(root+"/"+stem+".ptx");
      string line, symbol, tag=".visible .entry ";
      while(getline(file,line)) if(line.find(tag)==0) {
        symbol=line.substr(tag.size(),line.find('(')-tag.size()); break;
      }
      if(symbol.empty()) {fprintf(stderr,"missing PTX entry %s\n",stem.c_str()); exit(2);}
      CUmodule m; CUfunction f;
      OK(cuModuleLoad(&m,(root+"/"+stem+".cubin").c_str()));
      OK(cuModuleGetFunction(&f,m,symbol.c_str()));
      return f;
    };
    CUfunction p=entry("scheduler"),f=entry("forward"),a=entry("combine");
    OK(cuFuncSetAttribute(f,CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,232448));
    for(auto x:{count,blocks,d}) OK(cuMemsetD32(x,0xffffffff,1));
    OK(cuMemsetD8(w,0,728*128));
    for(int s=0;s<4;++s)
      OK(cuMemsetD16(v-256+U(s)*4096*8192,bits(float(s+1))>>16,4096*4096));
    OK(cuMemsetD32(partial,bits(16),9*elems)); OK(cuMemsetD32(logs,bits(20),9*rows));
    OK(cuCtxSynchronize());
    Arg qs(cq,{2}),ks(ck,{2}),ts(count,{1}),ms(blocks,{1}),ds(d,{1});
    auto combine=[&] {
      OK(cuMemsetD8Async(out,255,elems*2,stream)); OK(cuMemsetD8Async(lse,255,rows*4,stream));
      launch(a,512,256,17536,{{partial,{256,9,16},{2048,524288,128}},
        {logs,{256,9,16},{4096,256}},{out,{256,16},{2048,128}},{lse,{256,16},{256}},
        qs,ds,powerArg(8),256,powerArg(4),16,4096,1,0,qs});
      OK(cuStreamSynchronize(stream));
    };
    launch(p,1,32,4,{256,16384,0,qs,ks,1,148,9,powerArg(7),128,powerArg(6),64,ts,ms,ds});
    launch(f,144,512,232448,{0,0,0,{v,{128,16384,16},{4096,256}},{w,{728,16},{16}},
      {partial,{256,128,16,9},{2048,128,524288}},{logs,{256,16,9},{256,4096}},
      qs,ks,tma(q,true,false),tma(k,false,false),tma(v,false,true),0x3e47c895,0,0,256,16,1,9,
      1280,qs,ds,count,9,ds,ts});
    combine();
    unsigned b=readback<unsigned>(blocks,1)[0], n=readback<unsigned>(d,1)[0],
      tickets=readback<unsigned>(count,1)[0];
    printf("stages %u live %u tickets %u\n",b,n,tickets);
    good &= b==2 && n==4 && tickets==64;
    size_t pos=0;
    auto compare=[&](const char* name, CUdeviceptr ptr, size_t len) {
      auto bytes=readback<unsigned char>(ptr,len);
      if (variant==1) reference.insert(reference.end(),bytes.begin(),bytes.end());
      else {
        auto differences=[&] {
          size_t diff=0;
          for(size_t i=0;i<len;++i) diff+=reference.at(pos+i)!=bytes[i];
          return diff;
        };
        size_t diff=differences();
        printf("%s different bytes %zu of %zu\n",name,diff,len);
        good &= diff==0;
        if(ptr==out) {
          bytes[0]^=1;
          size_t changed=differences();
          printf("host control different bytes %zu\n",changed);
          good &= changed==1;
        }
      }
      pos+=len;
    };
    compare("stages",blocks,4);
    compare("live",d,4);
    compare("tickets",count,4);
    compare("partials",partial,9*elems*4);
    compare("logs",logs,9*rows*4);
    compare("output",out,elems*2);
    compare("lse",lse,rows*4);
    good &= pos==reference.size();
    for(int s=0;s<9;++s) {
      auto os=readback<float>(partial+4*elems*s,elems);
      auto ls=readback<float>(logs+4*rows*s,rows);
      int bad=0;
      for(auto x:os) bad+=s<4 ? !(abs(x-(s+1))<0.001) : x!=16;
      for(auto x:ls) bad+=s<4 ? !(abs(x-log(4096.))<0.001) : x!=20;
      printf("slot %d mismatches %d\n",s,bad); good &= bad==0;
    }
    for(int live:{4,1,5}) {
      if(live!=4) {OK(cuMemsetD32Async(d,live,1,stream)); combine();}
      auto os=readback<uint16_t>(out,elems);
      auto ls=readback<float>(lse,rows);
      float target=live==4 ? 2.5f : live==1 ? 1.f : 16.f;
      double expected=live==4 ? log(16384.) : live==1 ? log(4096.) : log(exp(20.)+16384.);
      int bad=0,baseline=0;
      for(auto x:os) {bad+=x!=(bits(target)>>16); baseline+=x==(bits(2.5f)>>16);}
      for(auto x:ls) {bad+=!(abs(x-expected)<0.001); baseline+=abs(x-log(16384.))<0.001;}
      printf("combine d=%d mismatches %d ordinary matches %d\n",live,bad,baseline);
      good &= bad==0 && baseline==(live==4 ? elems+rows : 0);
    }
  }
  OK(cuStreamDestroy(stream)); OK(cuDevicePrimaryCtxRelease(device));
  puts(good?"PASS":"FAIL"); return good?0:1;
}
