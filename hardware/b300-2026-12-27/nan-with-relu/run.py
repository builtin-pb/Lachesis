import ctypes as c,struct
L=c.CDLL('libcuda.so.1')
def ck(r,w):
    if r: raise SystemExit(f'{w} error {r}')
ck(L.cuInit(0),'init'); d=c.c_int(); ck(L.cuDeviceGet(c.byref(d),0),'dev'); x=c.c_void_p(); ck(L.cuCtxCreate_v2(c.byref(x),0,d),'ctx')
log=c.create_string_buffer(8192); opt=(c.c_int*2)(5,6); val=(c.c_void_p*2)(c.cast(log,c.c_void_p),c.c_void_p(8192)); m=c.c_void_p()
r=L.cuModuleLoadDataEx(c.byref(m),open('k.ptx','rb').read()+b'\0',2,opt,val)
if r: raise SystemExit(f'load {r} {log.value.decode()}')
f=c.c_void_p(); ck(L.cuModuleGetFunction(c.byref(f),m,b'relu0'),'fn')
w=[0x00000000,0x80000000,0x80000001,0x00000001,0xb2000000,0x32000000,0xb3000000,0xbf800000,0x3f800000,0xff800000,0x7f800000,0x7fc00000,0xffc00000,0xb3000001,0x33000001,0xb8000000]
P=[(a,b) for a in w for b in w]; n=len(P); src=b''.join(struct.pack('<II',a,b) for a,b in P)
a=c.c_uint64(); o=c.c_uint64(); ck(L.cuMemAlloc_v2(c.byref(a),c.c_size_t(8*n)),'mem'); ck(L.cuMemAlloc_v2(c.byref(o),c.c_size_t(16*n)),'mem')
ck(L.cuMemcpyHtoD_v2(a,src,c.c_size_t(8*n)),'in'); ps=(c.c_void_p*2)(c.cast(c.pointer(a),c.c_void_p),c.cast(c.pointer(o),c.c_void_p))
ck(L.cuLaunchKernel(f,1,1,1,n,1,1,0,None,ps,None),'launch'); ck(L.cuCtxSynchronize(),'sync')
b=c.create_string_buffer(16*n); ck(L.cuMemcpyDtoH_v2(b,o,c.c_size_t(16*n)),'out'); R=[struct.unpack_from('<4I',b.raw,16*i) for i in range(n)]
hi={};lo={};s={};raw={};neg={}
for (p,q),(x2,x1,xr,xn) in zip(P,R):
    hi.setdefault(p,set()).add(x2>>16); lo.setdefault(q,set()).add(x2&0xffff); s.setdefault(p,set()).add(x1&0xffff); raw.setdefault(p,set()).add(xr>>16); neg.setdefault(p,set()).add(xn>>16)
h=lambda S:','.join(f'{v:04x}' for v in sorted(S))
print('input     relu-high relu-low relu-scalar plain  relu-of-negated')
for v in w: print(f'{v:08x}  {h(hi[v]):9} {h(lo[v]):8} {h(s[v]):11} {h(raw[v]):6} {h(neg[v])}')
print('CONTROL plain conversion keeps -0:', raw[0x80000000]=={0x8000}); print('-0 to +0 in every relu form:', hi[0x80000000]==lo[0x80000000]==s[0x80000000]==neg[0]=={0})
