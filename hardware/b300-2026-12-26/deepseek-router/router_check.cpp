// Host-only driver for the six assembled B300 entry cubins. Run from their directory.
#include <cuda.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Words = vector<uint32_t>;
constexpr uint32_t poison=0xa5a5a5a5;
static void check(CUresult r) {
  if (r!=CUDA_SUCCESS) {
    const char* msg=nullptr;
    cuGetErrorString(r,&msg);
    throw runtime_error(msg ? msg : "CUDA failure");
  }
}
struct alignas(8) Args {
  unsigned char bytes[224]{};
  template<class V> void set(int off, V n){memcpy(bytes+off,&n,sizeof(n));}
};
static CUstream stream;
static CUfunction entry(const string& variant, const string& stage){
  CUmodule mod;
  check(cuModuleLoad(&mod,(variant+"-"+stage+".cubin").c_str()));
  string symbol="_ZN3moe3dev7routing15routingDeepSeek";
  symbol+=stage=="kernel" ? "27routingIndicesClusterKernel" : "17routingMainKernel";
  symbol+="INS2_12KernelParamsI";
  symbol+=stage=="bf16" ? "13__nv_bfloat16S5_" : "f13__nv_bfloat16";
  symbol+="Li256ELi8ELb1EEEEEvT_";
  CUfunction f;
  check(cuModuleGetFunction(&f,mod,symbol.c_str()));
  return f;
}
static void launch(CUfunction f,int blocks,Args& arg){
  CUlaunchAttribute attrs[2]{};
  attrs[0].id=CU_LAUNCH_ATTRIBUTE_PROGRAMMATIC_STREAM_SERIALIZATION;
  attrs[0].value.programmaticStreamSerializationAllowed=1;
  attrs[1].id=CU_LAUNCH_ATTRIBUTE_COOPERATIVE;
  attrs[1].value.cooperative=0;
  CUlaunchConfig cfg{unsigned(blocks),1,1,256,1,1,0,stream,attrs,2};
  void* argv[]={&arg};
  check(cuLaunchKernelEx(&cfg,f,argv,nullptr));
}
struct Data {
  vector<CUdeviceptr> live;
  CUdeviceptr ptr[224]{};
  Args a,b;
  int n,t,x,m;
  bool bf;
  vector<int> ids;
  CUdeviceptr alloc(int off,int nbytes){
    CUdeviceptr p;
    check(cuMemAlloc(&p,nbytes));
    live.push_back(p);
    ptr[off]=p;
    a.set(off,p);
    return p;
  }
  Data(int N, int logT, bool bf16):n(N),t(1<<logT),x(8*N),m(min(x,256)+(x-min(x,256))/t),bf(bf16),ids(x){
    a.set(0,257);
    alloc(8,2048); alloc(16,4); alloc(24,4*x); alloc(40,4*(m*t+1));
    alloc(48,4*m); alloc(56,4*m); alloc(64,4); alloc(72,2*x);
    alloc(88,256*n*(bf ? 2 : 4)); alloc(168,4*x); alloc(176,1024);
    a.set(96,n); a.set(100,256); a.set(104,logT); a.set(108,t); a.set(120,256);
    a.set(132,n); a.set(136,8); a.set(184,0x102008); a.set(188,8); a.set(192,32);
    a.set(196,4); a.set(200,8); a.set(204,0x80000001u); a.set(208,2); a.set(212,1);
    a.set(216,bf ? 1.f : 2.5f); a.set(220,1.e-20f);
    b=a; b.set(8,CUdeviceptr{0});
  }
  ~Data(){for(auto p:live) cuMemFree(p);}
  void input(int pattern){
    vector<float> logits(n*256,0.f),bias(256,0.f);
    if(pattern==1){
      fill(bias.begin(),bias.end(),.5f);
      fill(bias.begin()+128,bias.begin()+160,ldexpf(1.f,-26));
      bias[128]=1.f;
    }
    for(int row=0;row<n;row++){
      vector<int> best;
      if(pattern==2){
        for(int j=0;j<4;j++){
          int group=(3*row+j)%8;
          for(int k=0;k<2;k++){
            int e=32*group+(5*row+2*j+k)%32;
            logits[256*row+e]=2.f;
            best.push_back(e);
          }
        }
        sort(best.begin(),best.end());
      } else for(int j=0;j<8;j++) best.push_back(j);
      copy(best.begin(),best.end(),ids.begin()+row*8);
    }
    if(bf){
      vector<uint16_t> half;
      for(float u:logits) half.push_back(u ? 0x4000 : 0);
      check(cuMemcpyHtoD(ptr[88],half.data(),half.size()*2));
    } else check(cuMemcpyHtoD(ptr[88],logits.data(),4*logits.size()));
    check(cuMemcpyHtoD(ptr[176],bias.data(),1024));
    for(auto [off,len]:vector<pair<int,int>>{{8,512},{16,1},{24,x},{40,m*t+1},{48,m},{56,m},{64,1},{72,x/2},{168,x}})
      check(cuMemsetD32(ptr[off],poison,len));
    check(cuCtxSynchronize());
  }
  Words read(int off,int len) const {
    Words out(len);
    check(cuMemcpyDtoH(out.data(),ptr[off],4*len));
    return out;
  }
  struct Result {Words scratch,padded,place,token,batch,limit,tiles,weight,packed;};
  Result output() const {
    check(cuStreamSynchronize(stream));
    return {read(8,512),read(16,1),read(24,x),read(40,m*t+1),read(48,m),read(56,m),read(64,1),read(72,x/2),read(168,x)};
  }
  string mismatch(const Result& r) const {
    if(r.scratch!=Words(512,0)) return "scratch";
    vector<int> counts(256),first(256),used(m*t);
    Words batches(m,poison),limits(m,poison),tokens(m*t+1,poison);
    for(int e:ids) counts[e]++;
    int u=0;
    for(int e=0;e<256;e++){
      first[e]=u*t;
      int end=first[e]+counts[e];
      for(;u*t<end;u++){batches.at(u)=e; limits.at(u)=min(end,(u+1)*t);}
      for(int p=end;p<u*t;p++) tokens.at(p)=0xffffffff;
    }
    if(r.tiles[0]!=unsigned(u) || r.padded[0]!=unsigned(u*t))return "totals";
    if(r.batch!=batches || r.limit!=limits)return "tile";
    for(int i=0;i<x;i++){
      uint32_t w=bf ? 0x3e00 : 0x3ea0;
      if(r.packed[i]!=(unsigned(ids[i])<<16 | w))return "rank or packed weight";
      if(((r.weight[i/2]>>(16*(i%2)))&65535)!=w)return "weight";
      auto p=r.place[i];
      if(p<unsigned(first[ids[i]]) || p>=unsigned(first[ids[i]]+counts[ids[i]]) || used[p]++)return "bijection";
      tokens[p]=i/8;
    }
    return r.token==tokens ? "" : "inverse or padding";
  }
  void controls(Result r) const {
    auto mustFail=[&](uint32_t& n){n^=1; if(mismatch(r).empty())throw runtime_error("control passed");n^=1;};
    mustFail(r.packed[0]);mustFail(r.weight[0]);mustFail(r.limit[0]);mustFail(r.batch[0]);
    mustFail(r.token[0]);mustFail(r.token.back());mustFail(r.padded[0]);mustFail(r.tiles[0]);
    mustFail(r.scratch[0]);mustFail(r.place[0]);
    r.packed[0]^=65536;
    if(mismatch(r).empty())throw runtime_error("rank control passed");
    r.packed[0]^=65536;
    auto pad=find(r.token.begin(),r.token.end(),0xffffffff);
    if(pad!=r.token.end()) mustFail(*pad);
    r.place[1]=r.place[0];
    if(mismatch(r).empty())throw runtime_error("duplicate control passed");
  }
};
static float measure(CUfunction f,Data& d){
  CUevent start,stop;
  check(cuEventCreate(&start,0)); check(cuEventCreate(&stop,0));
  // Each cluster waits at entry. Its packed array remains immutable.
  for(int j=0;j<10;j++) launch(f,8,d.b);
  check(cuEventRecord(start,stream));
  for(int j=0;j<500;j++) launch(f,8,d.b);
  check(cuEventRecord(stop,stream)); check(cuEventSynchronize(stop));
  float ms;
  check(cuEventElapsedTime(&ms,start,stop));
  check(cuEventDestroy(start));check(cuEventDestroy(stop));
  return ms*2;
}
int main() try {
  check(cuInit(0));
  int count;
  check(cuDeviceGetCount(&count));
  if(count!=1)throw runtime_error("select one B300 with CUDA_VISIBLE_DEVICES");
  CUdevice dev;
  check(cuDeviceGet(&dev,0));
  int maj,minr;
  check(cuDeviceGetAttribute(&maj,CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR,dev));
  check(cuDeviceGetAttribute(&minr,CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR,dev));
  if(maj!=10 || minr!=3)throw runtime_error("requires sm_103a");
  CUcontext ctx;
  check(cuDevicePrimaryCtxRetain(&ctx,dev)); check(cuCtxSetCurrent(ctx));
  check(cuStreamCreate(&stream,CU_STREAM_NON_BLOCKING));
  CUfunction clusters[]={entry("plain","kernel"),entry("edited","kernel")};
  int cases=0;
  for(bool bf:{false,true}){
    string type=bf?"bf16":"fp32";
    CUfunction producers[]={entry("plain",type),entry("edited",type)};
    for(int n:{1,8,17,32,33,128,256})for(int p:{3,4,5,6,7}){
      Data d(n,p,bf);
      for(int pattern=0;pattern<3;pattern++)for(int v=0;v<2;v++){
        d.input(pattern);
        launch(producers[v],n,d.a);launch(clusters[v],8,d.b);
        auto r=d.output();
        auto err=d.mismatch(r);
        if(!err.empty()){
          fprintf(stderr,"MISMATCH %s N=%d T=%d pattern=%d variant=%d %s\n",type.c_str(),n,d.t,pattern,v,err.c_str());
          return 1;
        }
        d.controls(r);cases++;
      }
      if(p==3 && (n==8 || n==32 || n==256)){
        printf("%s N=%d T=8 cluster us per launch, plain edited",type.c_str(),n);
        for(int round=0;round<4;round++){
          float us[2];
          for(int v:{round%2,1-round%2}) us[v]=measure(clusters[v],d);
          printf("  %.3f %.3f",us[0],us[1]);
        }
        puts("");fflush(stdout);
      }
    }
  }
  printf("PASS %d pairs checked, all mutation controls rejected\n",cases);
  return 0;
} catch(const exception& e){fprintf(stderr,"ERROR %s\n",e.what());return 2;}
