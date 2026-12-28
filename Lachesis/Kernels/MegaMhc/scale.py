"""Seeded CPU experiments for scaling.md. No application imports."""
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "1"
import math
import numpy as np

f, d = np.float32, np.float64
row, col = 2, 1
log2e = np.uint32(0x3fb8aa3b).view(f)
nu, delta = f(2.**-126), f(2.**-149)
rng = np.random.default_rng(462)

def reference(x, n, eps):
    a = x.astype(d)
    a = np.exp(a - a.max(row, keepdims=True))
    a = a / a.sum(row, keepdims=True) + eps
    for i in range(2*n-1):
        a /= a.sum(1+i%2, keepdims=True) + eps
    return a

def approx(y, steps):
    # Start at binary64 rounded to FP32. Model.Fmt.ord orders both zeros
    # together. From +0 a step down gives the least negative subnormal.
    k = y.astype(f).view(np.int32) + np.int32(steps)
    return np.where(k < 0, 0x80000000 - k.astype(np.int64), k).astype(np.uint32).view(f)

def pairs(a, axis):
    i,j,k,l = a.transpose(2,0,1) if axis == row else a.transpose(1,0,2)
    s = (i+k)+(j+l) if axis == row else (i+j)+(k+l)
    return np.expand_dims(s,axis)

def reciprocal(y, direction):
    # FTZ on both sides. Infinite divisors give exact zero.
    y = np.where(abs(y)<nu, np.copysign(f(0),y), y)
    exact = 1.0/y.astype(d)
    # Bypass the positive-real step count on the special cases, including −0.
    special = (y==0)|np.isinf(y)
    z = np.where(special,exact.astype(f),approx(np.where(special,1.,exact),direction))
    return np.where(abs(z)<nu, np.copysign(f(0),z), z)

def simulate(x, n, eps, direction=0, exp_direction=None):
    if exp_direction is None:
        exp_direction = direction
    y = (x-x.max(row,keepdims=True))*log2e
    e = approx(np.exp2(y.astype(d)), np.where((y==0)|np.isneginf(y),0,2*exp_direction))
    a = (e.astype(d)*reciprocal(pairs(e,row),direction)+eps).astype(f)
    for i in range(2*n-1):
        a *= reciprocal(pairs(a,1+i%2)+eps,direction)
    return a.astype(d)

def metrics(x, n, eps, direction):
    out = simulate(x,n,eps,direction)
    ideal = reference(x,n,eps)
    width = np.ptp(x.astype(d),axis=row).max(axis=1)
    assert width.max() <= 65
    t = 2*n-1
    h = t*(1.3 + .3*width + (t-1)/8)
    bound = 1e-6*ideal*(.5 + 2.01*h[:,None,None]*(1-ideal))
    def residual(a,axis):
        return abs(a.sum(axis)-1)
    col_limit = residual(ideal,col)*1.002 + .5e-6
    assert (out>0).all() and (abs(out-ideal)<=bound).all()
    assert (residual(out,col)<=col_limit).all()
    return np.array([width,abs(out-ideal).max((1,2)),bound.max((1,2)),
        residual(out,row).max(1),(residual(ideal,row)+bound.sum(row)).max(1),
        residual(out,col).max(1),col_limit.max(1)])

def report(name,x,n,eps,direction=0):
    summary = metrics(x,n,eps,direction)
    print(name,len(x),"matrices, passes",n,"epsilon",eps)
    print("median",np.median(summary,axis=1))
    print("max   ",summary.max(axis=1))
    if len(x)==1:
        print(x[0])
        print("real row sums",reference(x,n,eps)[0].sum(1))

def search(pool,n,eps,limit,goal,direction):
    for sd in [None,2,1,.4,.1,.01,.001,.0001,.00001]:
        if sd is None:
            x = pool
        else:
            x = np.tile(best,(64,1,1))
            x[128:] += rng.normal(scale=sd,size=x[128:].shape).astype(f)
            x = x.clip(-limit,limit)
        rank = metrics(x,n,eps,direction)[goal].argsort()
        best = x[rank[-128:]]
    return best[-1:]

def spread_tail(width):
    # Integrate the density of a maximum in one row with at least one
    # other logit farther than width away. Four independent rows.
    def cdf(z):
        return math.erfc(-z/math.sqrt(2))/2
    def term(z):
        a = cdf(z)
        b = cdf(z-width/math.sqrt(1+20480*.02**2))
        return math.exp(-z*z/2)*b*(3*a*a-3*a*b+b*b)
    p = 4*math.fsum(term(k/2000) for k in range(-32000,32001))/2000/math.sqrt(2*math.pi)
    return -math.expm1(4*math.log1p(-p))

def errors():
    print("D, weight error / bound, row error / bound, column error / bound")
    for D in [20,32,65]:
        print("tail",D,spread_tail(D))
    x = rng.normal(scale=np.sqrt(20480*.02**2+1),size=(8192,4,4)).astype(f)
    eps = f(1e-6)
    report("synthetic",x,20,eps)
    patterns = (((np.arange(65536)[:,None]>>np.arange(16))&1)*2-1).reshape(-1,4,4).astype(f)
    sign = np.where(np.arange(4)==0,1,-1)
    for limit,e in [(10,eps),(10,f(2.**-21)),(32.5,f(2.**-21))]:
        print("box",limit)
        pool = np.concatenate((limit*patterns,rng.uniform(-limit,limit,(8192,4,4)).astype(f),x.clip(-limit,limit)))
        for goal,name,direction in [(3,"row",0),(1,"weight",sign[:,None]*sign[None,:]),(5,"column",-1)]:
            worst = search(pool,20,e,limit,goal,direction)
            report(name,worst,20,e,direction)
        # A row takes almost all of three columns, plus a quarter of the fourth.
        hostile = np.full((1,4,4),-limit,dtype=f)
        hostile[:,:,0] = limit
        hostile[:,0,1:] = limit-5.73
        report("single pass",hostile,1,e)

def gain():
    # Each stress perturbation in rcp goes upward, separately in every lane.
    # Vary first-row ex2 rounding, epsilon, range and pass count.
    top = np.finfo(f).max
    best = 0.
    total = 0
    for width in [85,105,1000,top]:
        x = (rng.uniform(-.5,.5,(2048,4,4))*width).astype(f)
        if width==top:
            x[0,:,0],x[0,:,1:] = top,-top
        for e in [f(1677724*delta),nu,f(1e-6),f(.01),f(2.**126),top]+([f(0),delta] if width==85 else []):
            for n in [1,2,20,101]:
                y = simulate(x,n,e,1,-1)
                assert np.isfinite(y).all() and (y>=0).all()
                excess = y.sum(col).max()-1
                best = max(best,excess)
                total += len(x)
    print("full gain trials",total,"max excess",best)
    # Search the last division separately. Draw four values sharing
    # an exponent, or spread over many orders, including subnormals.
    for wide in [False,True]:
        for k in range(16):
            a = rng.random((16384,4,4))
            v = np.ldexp(a,rng.integers(-149,129,size=a.shape if wide else (len(a),1,4))).astype(f)
            denom = pairs(v,col)
            y = v*reciprocal(denom,1)
            ok = (denom>=nu)[:,0,:]
            excess = (y.astype(d).sum(col)[ok]-1).max()
            best = max(best,excess)
    print("last-division trials",2*16*16384*4,"max excess overall",best)
    assert 0 < best <= 5e-7
    x = np.zeros((1,4,4),f)
    x[:,:,1:] = -200
    for k in [0,1,1677723,1677724]:
        y = simulate(x,1,f(k*delta),1,-1 if k else 0)
        print("underflow control, epsilon in least subnormals",k,y[0,0])
        assert np.isfinite(y).all() == (k>=1677724)
    x = np.zeros((1,4,4),f)
    x[0,0,1] = -200
    y = simulate(x,1,f(0),1,-1)
    print("zero epsilon, finite negative output", y[0,0,1])
    assert np.isfinite(y).all() and y[0,0,1]<0

errors()
with np.errstate(over="ignore",divide="ignore",invalid="ignore"):
    gain()
