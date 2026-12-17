"""Numerical matching in the same vector potential gauge as Interior.lean.

All profiles use radius r and the phase tau=k*(s-2 log r). D=r*d/dr
at fixed time. The secondary modes are differentiated as curls.
"""
import numpy as np
from numpy.polynomial.legendre import leggauss, legvander, legder, legval
from poloidal import k, freq, lam, coefficients, primary, angular, transport, evaluate

N = 10
J = 10


def window(r,lo,hi):
    """Real.smoothTransition, plus D, D^2, D^3, applied to squared radius."""
    y = (r*r-lo*lo)/(hi*hi-lo*lo)
    inside = (y>0)&(y<1)
    u = np.where(inside,y,.5)
    a,b = 1/u,1/(1-u)
    t = np.exp(-abs(b-a))
    h = np.where(b>a,1/(1+t),t/(1+t))
    # Compute h(1-h) without cancellation near h=1.
    q = t/(1+t)**2
    j1,j2,j3 = a*a+b*b,2*(b**3-a**3),6*(a**4+b**4)
    dy = 2*r*r/(hi*hi-lo*lo)
    h1 = q*j1
    h2 = q*(j2+(1-2*h)*j1*j1)
    h3 = q*(j3+3*(1-2*h)*j1*j2+(1-6*q)*j1**3)
    return np.array([np.where(inside,val,alt) for val,alt in zip(
        [h,dy*h1,dy*dy*h2+2*dy*h1,dy**3*h3+6*dy*dy*h2+4*dy*h1],
        [1.*(y>=1),0.,0.,0.])])


def exterior_main(r):
    a = primary(N)
    j = np.arange(N+1)
    c = -1-2*j-2j*k
    return np.array([r[:,None]**(-1-2*j)@(a*c**d) for d in range(3)])


def multiply(h,v):
    return np.array([h[0]*v[0],h[1]*v[0]+h[0]*v[1],
                     h[2]*v[0]+2*h[1]*v[1]+h[0]*v[2]])


def main_operator(r,f):
    return (.5+1j*k)*f[0]+.5*f[1]-(f[2]+f[1]-380*f[0])/r**2


def jets(r,lo,hi,amp,fit=None,response=None):
    """Velocity, D velocity and residual without transport for both families."""
    ramp = window(r,lo,hi)
    a = multiply(ramp,exterior_main(r))
    if fit is not None:
        a += np.einsum('drj,j->dr',basis(r,lo,hi,len(fit)),fit)
    U = np.array([a[0],a[1],main_operator(r,a)])
    y = coefficients(N,J)
    powers = -3-2*np.arange(J+1)[:,None,None] - 2j*freq[None,:,:]
    rad = r[:,None]**(-3-2*np.arange(J+1))
    rr = r[:,None,None]
    def radial(row,col,offset):
        return np.array([np.tensordot(rad,y[:,row,:,:,col]*(powers+offset)**i,axes=1)
                         *rr**offset for i in range(3)])
    v,t,p = radial(0,0,0),radial(0,1,0),radial(4,0,1)
    # The monopole has no velocity. Its pressure remains present.
    v[:,:, :,0] = 0
    t[:,:, :,0] = 0
    invlam = 1/np.maximum(lam,1)
    H = ramp[:,:,None,None]
    f = multiply(H,v)
    g = multiply(H,t)+multiply(H[1:],v)*invlam
    pressure = multiply(H,p)
    # Core strain in the P_2 mode. The potential is a radial multiple
    # of n cross grad_S P_2 and therefore uses the same product rule.
    L = -ramp.copy()
    L[0] += 1
    cv = np.tile(-2*amp*r,(3,1))
    f[:,:,0,1] += multiply(L,cv)
    g[:,:,0,1] += multiply(L,cv/2)+multiply(L[1:],cv)/6
    for j,b in [(0,-amp**2),(1,amp-amp**2)]:
        pressure[:,:,0,j] += multiply(L,b*np.array([r*r,2*r*r,4*r*r]))
    if response is not None:
        # Compact additional P2 terms. response returns a radial component
        # and three logarithmic derivatives at fixed physical time.
        radial_jet = response(r,lo,hi)
        f[:,:,:,1] += radial_jet[:3]
        g[:,:,:,1] += (2*radial_jet[:3]+radial_jet[1:])/6
    # Test divergence mode by mode, including the derivative of the window.
    div = f[1]+2*f[0]-lam*g[0]
    assert np.max(abs(div)/(1+abs(f[1])+abs(lam*g[0])))<2.e-12
    lf = ((.5+1j*freq)*f[0]+.5*f[1]+pressure[1]/rr-
          (f[2]+f[1]-(lam+2)*f[0]+2*lam*g[0])/rr**2)
    lg = ((.5+1j*freq)*g[0]+.5*g[1]+pressure[0]/rr-
          (g[2]+g[1]-lam*g[0]+2*f[0])/rr**2)
    return U,np.stack([np.stack([f[0],g[0]],axis=-1),
                       np.stack([f[1],g[1]],axis=-1),np.stack([lf,lg],axis=-1)]),pressure[0]


def fields(r,mu,alpha,tau,lo,hi,amp,fit=None,response=None):
    base,table = angular(mu,alpha)
    U,V,P = jets(r,lo,hi,amp,fit,response)
    phase = np.exp(1j*tau)[:,None]
    def secondary(row,Y):
        a = (row.reshape(len(r),2,-1)@Y.reshape(len(lam)*2,-1)).reshape(
            len(r),2,len(mu),len(alpha),3)
        return a[:,0,:,:,None,:].real+(a[:,1,:,:,None,:]*phase**2).real
    def val(i,j):
        return ((U[i][:,None,None,None,None]*phase).real*base[j][:,:,None,:]+
                secondary(V[i],table[j]))
    w = val(0,0)
    tr = transport(w,val(1,0),val(0,1),val(0,2),mu)/r[:,None,None,None,None]
    p = secondary(np.stack([P,0*P],axis=-1),table[0])[...,0]
    return w,p,val(2,0),tr


def bound(R):
    f,d,_ = exterior_main(np.array([float(R)]))[:,0]
    B = (R**2/4-.5)*abs(f)**2-(d*f.conjugate()).real
    return B,1520*B/R


def shell(lo,hi,amp,nr=100,nmu=56,nq=9,fit=None):
    x,w = leggauss(nr)
    r = lo+(hi-lo)*(1+x)/2
    mu,v = leggauss(nmu)
    alpha = 2*np.pi*(np.arange(nq)+.16)/nq
    tau = alpha+.43
    acc = np.zeros(5)
    # Exact time and azimuthal means for these finite harmonics.
    A = angular(mu,alpha)[0][0]
    sq = ((A*A).sum(-1).mean(-1)@v)
    for part in np.array_split(np.arange(len(r)),(nr+9)//10):
        _,_,lin,tr = fields(r[part],mu,alpha,tau,lo,hi,amp,fit)
        def avg(a):
            return (a*a).sum(-1).mean((2,3))@v
        def proj(a):
            dot = (a*A[:,:,None,:]).sum(-1)
            return abs(2*((dot*np.exp(-1j*tau)).mean((2,3))@v)/sq)**2
        val = np.array([2*np.pi*avg(z) for z in [lin,tr,lin+tr]]+
                       [proj(lin),proj(tr)])
        acc += (hi-lo)/2*(val@(w[part]*r[part]**2))
    assert acc[3] >= bound(hi)[1]*(1-1.e-6)
    return acc


def test_endpoints():
    r = np.array([40.,48.,64.])
    mu,alpha,tau = np.array([-.37,.01,.21]),np.array([.1,.6]),np.array([.71,4.])
    u,p,res,_ = evaluate(1/r,mu,alpha,tau,N,J)
    a,b,l,n = fields(r,mu,alpha,tau,22,40,1.e-4)
    print('Exterior max differences in velocity, pressure and residual',
          np.max(abs(a-u)),np.max(abs(p-b)),np.max(abs(l+n-res)))
    for x,y in [(a,u),(p,b),(l+n,res)]:
        np.testing.assert_allclose(x,y,rtol=0,atol=5.e-15)
    a,b,l,n = fields(np.array([5.,12.,22.]),mu,alpha,tau,22,40,1.e-4)
    print('Core max residual',np.max(abs(l+n)))
    assert np.max(abs(l+n)) < 1.e-16


def basis(r,lo,hi,size):
    """Compactly supported primary amplitudes and their D derivatives."""
    h,h1,h2,_ = window(r,lo,hi)
    q = np.array([h*(1-h),h1*(1-2*h),h2*(1-2*h)-2*h1*h1])
    edge = multiply(q,np.array([1/r,(-1-2j*k)/r,(-1-2j*k)**2/r]))
    # Scale the polynomial coordinate on the active part of the window.
    # This is the same finite span, with better conditioning at the ends.
    x = (2*r-hi-lo)/(.65*(hi-lo))
    dx = 2*r/(.65*(hi-lo))
    y = legvander(x,size-1)
    d = legval(x,legder(np.eye(size))).T
    d2 = legval(x,legder(np.eye(size),2)).T
    return multiply(edge[:,:,None],np.array([y,dx[:,None]*d,dx[:,None]**2*d2+dx[:,None]*d]))


def fit_linear(lo,hi,size=22):
    """Minimize the linear degree-19 error in the overlap."""
    x,w = leggauss(210)
    r = lo+(hi-lo)*(x+1)/2
    z = r*np.sqrt(w)
    l = main_operator(r[:,None],basis(r,lo,hi,size))
    y = main_operator(r,multiply(window(r,lo,hi),exterior_main(r)))
    out,_,rank,_ = np.linalg.lstsq(z[:,None]*l,-z*y,rcond=1.e-11)
    assert rank == size
    return out


if __name__=='__main__':
    test_endpoints()
    print('Amplitude of the axisymmetric strain d=1e-5. Squared integrals, period 9/25.')
    print('lo hi fit  linear+pressure    transport         total         projected linear    projected transport   lower bound')
    for lo,hi in [(22,40),(22,48),(22,64),(22,80),(22,100),(22,128),(24,160)]:
        for size in (0,22):
            fit = fit_linear(lo,hi,size) if size else None
            a = shell(lo,hi,1.e-5,nr=148,fit=fit)
            print(f'{lo:2} {hi:3} {size:2}',*(f'{x:16.9g}' for x in [*a,bound(hi)[1]]),flush=True)
