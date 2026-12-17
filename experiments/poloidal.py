"""Exterior similarity experiment with pressure and velocity correction.

The exterior recurrence is numerical and outside the Lean library.
Floating point output here is a diagnostic, without interval bounds.
Components of vector fields use the orthonormal frame (radial, polar, azimuthal).
"""
from fractions import Fraction
from functools import lru_cache
import numpy as np
from numpy.polynomial.legendre import leggauss, legvander, legder, legval
k = 2*np.pi/.36

degrees = np.r_[np.arange(0, 39, 2), 38]
lam = degrees * (degrees + 1)
freq = np.array([0., 2*k])[:, None]


def zonal():
    """Exact Legendre expansion of D and Q with the m=38 column appended."""
    def mu(a):
        b = [Fraction(0)] * (len(a)+1)
        for L, c in enumerate(a):
            b[L+1] += c * Fraction(L+1, 2*L+1)
            if L:
                b[L-1] += c * Fraction(L, 2*L+1)
        return b

    a = [Fraction(1)]
    for i in range(19):
        if i == 18:
            h36 = a + [Fraction(0)]*2
        a = [x-y for x,y in zip(a+[0,0], mu(mu(a)))]
    assert all(x == 0 for x in a[1::2]+h36[1::2])
    D = [x-y/2 for x,y in zip(h36[::2],a[::2])] + [Fraction(-1,2)]
    Q = [x/2+y/76 for x,y in zip(h36[::2],a[::2])] + [Fraction(1,76)]
    return np.array([D,Q],dtype=float)


def primary(N):
    # Velocity r^-1 Re[exp(i tau) sum_j A_j r^(-2j)] A(n).
    a = [1.+0j]
    for j in range(N):
        c = -1-2*j-2j*k
        a.append(a[-1]*(380-c*(c+1))/(j+1))
    return np.array(a)


def laplace(c, v, t):
    x = c*(c+1)-lam
    return (x-2)*v+2*lam*t, x*t+2*v


@lru_cache(None)
def coefficients(N, J):
    """Order j of the quadratic response uses r^(-3-2j), pressure r^(-2-2j)."""
    assert 0 <= J <= 2*N
    A = primary(N)
    T = np.array([np.convolve(A,A.conj()).real, np.convolve(A,A)])/2
    D,Q = zonal()
    rows = []
    lr,lt = 0.,0.
    for j in range(J+1):
        a = -1-2*j-2j*freq
        b,c = a-1,a-2
        f = -D*T[:,j,None]-lr
        g = Q*T[:,j,None]-lt
        p = (lam*g-a*f)/(a*b-lam)
        v,t = (f+b*p)/(j+1),(g+p)/(j+1)
        assert np.max(abs(a*v-lam*t)/(1+abs(f)+abs(lam*g))) < 2.e-12
        lr,lt = laplace(c,v,t)
        # Store field, r derivative times r, pressure gradient times r^3+2j
        # plus drift, Laplacian times r^5+2j, and pressure.
        rows.append(np.stack([np.stack(pair,axis=-1) for pair in
                              [(v,t),(c*v,c*t),(b*p-(j+1)*v,p-(j+1)*t),
                               (lr,lt),(p,0*p)]]))
    return np.array(rows)


def angular(mu, alpha):
    """Return primary, radial scalar harmonics and surface gradients,
    including derivatives of spherical components at fixed frame."""
    h = np.sqrt(1-mu**2)
    m,H = mu[:,None],h[:,None]
    S,C = np.sin(alpha),np.cos(alpha)
    Z = m*0+S*0
    stack = lambda *x: np.stack(x,axis=-1)
    base = stack(Z, H**18*S, m*H**18*C)
    theta = stack(Z, 18*m*H**17*S, (18*m*m-H*H)*H**17*C)
    phi = stack(Z, 19*H**18*C, -19*m*H**18*S)
    # 20 zonal modes and one tesseral column with m=L=38.
    P = legvander(mu,38)[:,::2].T
    Pt = -h*legval(mu,legder(np.eye(39)[:,::2]))
    Y = np.empty((len(lam),len(mu),len(alpha)))
    T = np.empty_like(Y)
    Y[:-1], T[:-1] = P[:,:,None],Pt[:,:,None]
    Y[-1], T[-1] = H**38*np.cos(2*alpha),38*m*H**37*np.cos(2*alpha)
    U,Ut,Up,Tp = [np.zeros_like(Y) for _ in range(4)]
    U[-1] = -38*H**37*np.sin(2*alpha)
    Ut[-1] = -38*37*m*H**36*np.sin(2*alpha)
    Up[-1] = -38**2*H**37*np.cos(2*alpha)
    Tp[-1] = -38**2*m*H**37*np.sin(2*alpha)
    Tt = -m/H*T-lam[:,None,None]*Y-Up/H
    O = np.zeros_like(Y)
    def pair(a,b,c):
        return np.stack([stack(a,O,O),stack(O,b,c)],axis=1)
    return (base,theta,phi), (pair(Y,T,U),pair(T,Tt,Ut),pair(H*U,Tp,Up))


def transport(w, dr, dt, dp, mu):
    """(w dot grad) w times r. dr already includes r."""
    m = mu[None,:,None,None]
    h = np.sqrt(1-m*m)
    x,y,z = np.moveaxis(w,-1,0)
    polar = dt + np.stack([-y,x,0*z],axis=-1)
    az = dp + np.stack([-h*z,-m*z,h*x+m*y],axis=-1)
    return x[...,None]*dr + y[...,None]*polar + (z/h)[...,None]*az


def evaluate(u, mu, alpha, tau, N, J):
    """Outer product grid of inverse radii, cos(colatitude), 19φ, and phase."""
    (A,At,Ap), (Y,Yt,Yp) = angular(mu,alpha)
    phase = np.exp(1j*tau)
    weights = u[:,None]**(2*np.arange(N+1))
    a = primary(N)
    c = -1-2*np.arange(N+1)-2j*k
    def lift(b):
        return ((weights@b)[:,None]*phase).real[:,None,None,:,None]
    u = u[:,None,None,None,None]
    scale = u*lift(a)
    W = scale*A[:,:,None,:]
    Wr = u*lift(a*c)*A[:,:,None,:]
    Wt,Wp = scale*At[:,:,None,:],scale*Ap[:,:,None,:]
    # All earlier primary coefficients cancel in the linear operator.
    L = u**(3+2*N)*((380-c[-1]*(c[-1]+1))*a[-1]*phase).real[:,None]*A[:,:,None,:]
    raw = L+u*transport(W,Wr,Wt,Wp,mu)
    if J < 0:
        return W, W[...,0]*0, raw, raw
    row = np.tensordot(weights[:,:J+1],coefficients(N,J),axes=1)
    def response(i, table):
        values = (row[:,i].reshape(len(u),2,-1) @
                  table.reshape(len(lam)*2,-1)).reshape(len(u),2,len(mu),len(alpha),3)
        return values[:,0,:,:,None,:].real+(values[:,1,:,:,None,:]*(phase**2)[:,None]).real
    V = W+u**3*response(0,Y)
    Vr = Wr+u**3*response(1,Y)
    Vt,Vp = Wt+u**3*response(0,Yt),Wp+u**3*response(0,Yp)
    pressure = (u**2*response(4,Y))[...,0]
    lin = L+u**3*response(2,Y)-u**5*response(3,Y)
    residual = lin+u*transport(V,Vr,Vt,Vp,mu)
    return V,pressure,residual,raw


def norms(N,J,lo=64.,hi=80.,nr=48,nmu=84,nq=9):
    assert -1 <= J <= N and hi > lo > 0
    x,w = leggauss(nr)
    mu,wm = leggauss(nmu)
    u = ((1-x)/hi+(1+x)/lo)/2
    q = 2*np.pi*(np.arange(nq)+.29)/nq
    _,_,res,raw = evaluate(u,mu,q,q+.21,N,J)
    def integrate(field):
        val = (field**2).sum(-1).mean(axis=(2,3))
        return np.pi*(1/lo-1/hi)*((w/u**4)@val@wm)
    return np.array([integrate(raw),integrate(res)])


if __name__ == '__main__':
    N = 10
    print('Exploratory time-mean integrals of squared residual, period 0.36')
    print('Inverse-radius expansion N=10. J=-1 gives zero pressure and no secondary field.')
    print(' J    shell 64..80        exterior >=64')
    for j in [-1,0,1,2,3,4,6,8,10]:
        vals = [norms(N,j,hi=right)[1] for right in [80.,np.inf]]
        print(f'{j:2}',*(f'{x:18.11g}' for x in vals),flush=True)
    for right in [80.,np.inf]:
        a = norms(N,N,hi=right)
        b = norms(N,N,hi=right,nr=58,nmu=96,nq=11)
        print('refinement',right,'relative change',abs(a/b-1))
        np.testing.assert_allclose(a,b,rtol=1.e-9,atol=0)
    print('No rigorous enclosure. No extension to the core or certificate bounds.')
