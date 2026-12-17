"""Joint velocity and pressure solve in the transition. Numerical only.

The boundary data, period and strain agree with the previous trial. At
every radius we differentiate the FULL nonlinear momentum operator and
assemble the angular inner products before combining radial coefficients.
"""
from math import comb
from dataclasses import dataclass
import numpy as np
from numpy.polynomial.legendre import leggauss, legvander, legval, legder
from interior import jets, window, multiply, main_operator, exterior_main, k
from poloidal import angular,lam,transport

LO,HI,STRAIN = 22.,40.,1.e-5


def integrate_grid(edge,orders):
    cuts = [LO,LO+edge,HI-edge,HI]
    r,w = [],[]
    for a,b,n in zip(cuts,cuts[1:],orders):
        z,v = leggauss(n)
        r.extend((a+b)/2+(b-a)*z/2)
        w.extend((b-a)*v/2)
    return np.array(r),np.array(w)


def product(a,b):
    return np.array([sum(comb(i,j)*a[j]*b[i-j] for j in range(i+1))
                     for i in range(min(len(a),len(b)))])


def phase_derivatives(y,m):
    # D=r partial_r at fixed s, including the phase exp(i m k (s-log r^2)).
    return np.array([sum(comb(i,j)*(-2j*m*k)**(i-j)*y[j] for j in range(i+1))
                     for i in range(len(y))])


def poly_basis(r,count):
    x = (2*r-HI-LO)/(HI-LO)
    u = (2*r/(HI-LO))[:,None]
    a = legvander(x,count-1)
    d,dd,ddd = (legval(x,legder(np.eye(count),j)).T for j in (1,2,3))
    return np.array([a,u*d,u*d+u**2*dd,u*d+3*u**2*dd+u**3*ddd])


def carrier(r,n,edge):
    # At both ends use a flat cutoff on top of a simple zero.
    # All derivatives match the original core and exterior.
    left,right = window(r,LO,LO+edge),-window(r,HI-edge,HI)
    right[0]+=1
    t = (r-LO)*(HI-r)
    y = np.array([t]+[(LO+HI)*r-2**i*r*r for i in [1,2,3]])/81.
    cutoff = product(product(left,right),y)
    base = product(cutoff[:,:,None],poly_basis(r,n))
    return phase_derivatives(product(base,np.array([(-1)**i/r for i in range(4)])[:,:,None]),1)


def fit_seed(edge,n,grid=(56,160,56)):
    r,w = integrate_grid(edge,grid)
    z = r*np.sqrt(w)
    l = main_operator(r[:,None],carrier(r,n,edge))*z[:,None]
    b = main_operator(r,multiply(window(r,LO,HI),exterior_main(r)))*z
    a,_,rank,_ = np.linalg.lstsq(l,-b,rcond=1.e-11)
    assert rank==n
    return a


def seed_check(edge,n):
    a = fit_seed(edge,n)
    r,w = integrate_grid(edge,(85,236,85))
    b = main_operator(r,multiply(window(r,LO,HI),exterior_main(r)))
    l = main_operator(r[:,None],carrier(r,n,edge))
    return (w*r*r)@abs(b+l@a)**2


# Angular columns are paired with 1, cos(2 tau), -sin(2 tau).
# The first two columns are the primary cos(tau), -sin(tau) terms.
def index(mode,component,t):
    return 2+6*mode+3*component+t


@dataclass(frozen=True)
class Choice:
    edge: float = .001
    radial: int = 48
    modes: tuple = (1,2,3,4,7,12,19,20)
    velocity: int = 6
    pressure: int = 8


def matrices(r,choice):
    """Map linear parameters to (W, DW, linear momentum), plus pressure values."""
    nc = 2+6*len(lam)
    U,V,P = jets(r,LO,HI,STRAIN)
    y = np.zeros((len(r),3,nc))
    y[:,:,0],y[:,:,1] = U.real.T,U.imag.T
    def flatten(z):
        return np.stack((z[:,:,0].real,z[:,:,1].real,z[:,:,1].imag),axis=-1)
    y[:,:,2:] = flatten(V).transpose(1,0,2,3,4).reshape(len(r),3,-1)
    p = np.zeros((len(r),nc))
    p[:,2:].reshape(len(r),-1,2,3)[:,:,0,:] = flatten(P[None])[0]
    # Keep the phase convention explicit for the time-dependent coefficients.
    n1 = 2*choice.radial
    nv = 3*len(choice.modes)*choice.velocity
    npres = 3*(len(choice.modes)+1)*choice.pressure
    D = np.zeros((len(r),3,nc,n1+nv+npres))
    pd = np.zeros_like(D[:,0])
    car = carrier(r,choice.radial,choice.edge)
    op = main_operator(r[:,None],car)
    for row,values in enumerate([car[0],car[1],op]):
        D[:,row,0,:n1:2],D[:,row,1,:n1:2] = values.real,values.imag
        D[:,row,0,1:n1:2],D[:,row,1,1:n1:2] = -values.imag,values.real
    h = window(r,LO,HI)
    g = -h.copy()
    g[0] += 1
    q = product(h,g)
    basis = product(q[:,:,None],poly_basis(r,max(choice.velocity,choice.pressure)))
    rr = r[:,None]
    for kind in ['velocity','pressure']:
        press = kind=='pressure'
        size = choice.pressure if press else choice.velocity
        start = n1+nv if press else n1
        for j,m in enumerate(((0,)+tuple(choice.modes) if press else choice.modes)):
            for t,omega in enumerate([0,2,2]):
                params = slice(start+(3*j+t)*size,start+(3*j+t+1)*size)
                a = phase_derivatives(basis[:,:,:size],omega)*(1j if t==2 else 1.)
                def save(arr,b,col):
                    if t==0:
                        arr[:,index(m,col,0),params] = b.real
                    else:
                        arr[:,index(m,col,1),params] = b.real
                        arr[:,index(m,col,2),params] = b.imag
                if press:
                    save(pd,a[0],0)
                    save(D[:,2],a[1]/rr,0)
                    if m:
                        save(D[:,2],a[0]/rr,1)
                else:
                    e = lam[m]
                    b = (2*a[:3]+a[1:])/e
                    assert np.allclose(e*b[0],2*a[0]+a[1],rtol=1.e-13,atol=1.e-14)
                    for row in (0,1):
                        save(D[:,row],a[row],0)
                        save(D[:,row],b[row],1)
                    drift = .5+1j*omega*k
                    save(D[:,2],drift*a[0]+.5*a[1]-
                         (a[2]+a[1]-(e+2)*a[0]+2*e*b[0])/rr**2,0)
                    save(D[:,2],drift*b[0]+.5*b[1]-
                         (b[2]+b[1]-e*b[0]+2*a[0])/rr**2,1)
    return y,D,p,pd,(n1,n1+nv,n1+nv+npres)


def geometry(mu,alpha,tau):
    """Columns B and covariant angular derivatives in an orthonormal frame."""
    A,Y = angular(mu,alpha)
    time1 = np.array([np.cos(tau),-np.sin(tau)])
    time2 = np.array([np.ones_like(tau),np.cos(2*tau),-np.sin(2*tau)])
    def cols(u,v):
        a = np.einsum('mac,it->imatc',u,time1)
        b = np.einsum('ijmac,lt->ijlmatc',v,time2)
        return np.concatenate([a,b.reshape(-1,*a.shape[1:])],axis=0)
    B,T,U = [cols(u,v) for u,v in zip(A,Y)]
    m = mu[None,:,None,None]
    h = np.sqrt(1-m*m)
    T[...,0] -= B[...,1]
    T[...,1] += B[...,0]
    U[...,0] -= h*B[...,2]
    U[...,1] -= m*B[...,2]
    U[...,2] += h*B[...,0]+m*B[...,1]
    U /= h[...,None]
    return [a.reshape(len(a),-1,3) for a in [B,T,U]]


def angular_weights(w,na,nt):
    return np.repeat(w*(2*np.pi/(na*nt)),na*nt)


def make_angles(nm,nq,offset):
    mu,v = leggauss(nm)
    alpha = 2*np.pi*(np.arange(nq)+offset)/nq
    tau = alpha+.224+offset
    return geometry(mu,alpha,tau),angular_weights(v,nq,nq)


def angular_values(y,geo,r):
    B,T,U = geo
    w,wr,l = (y@B.reshape(len(B),-1)).reshape(3,-1,3)
    dt,dp = [(y[0]@a.reshape(len(B),-1)).reshape(-1,3) for a in (T,U)]
    g = np.stack([wr,dt,dp],axis=1)/r
    n = np.einsum('pi,pic->pc',w,g)
    return w,g,l,n


class Grid:
    def __init__(self,choice,rgrid=(34,110,34),nm=40,nq=7,offset=.17):
        self.choice = choice
        self.r,self.w = integrate_grid(choice.edge,rgrid)
        self.w *= self.r**2
        self.geo,self.s = make_angles(nm,nq,offset)
        self.y,self.D,_,_,self.cut = matrices(self.r,choice)
        self.active = np.flatnonzero(np.any(self.D!=0,axis=(0,1,3)))
        self.rows = [(i,j) for i in range(3) for j in self.active if np.any(self.D[:,i,j])]
        self.groups = [np.array([j for m,j in self.rows if m==i]) for i in range(3)]
        self.small = self.D[:,tuple(i for i,j in self.rows),tuple(j for i,j in self.rows)]
        self.B = [a[self.groups[0]] for a in self.geo]
        self.C = self.geo[0][self.groups[1]]
        self.L = self.geo[0][self.groups[2]]
        del self.D

    def value(self,x,jac=False,details=False):
        npar = self.cut[-1]
        mat = np.zeros((npar,npar))
        rhs = np.zeros(npar)
        cost,linear,transport_cost = 0.,0.,0.
        shape = self.y.shape
        addition = np.zeros(shape)
        addition[:,tuple(i for i,j in self.rows),tuple(j for i,j in self.rows)] = self.small@x
        B,T,U = self.B
        ref = self.geo[0][:2]
        sq = np.einsum('pc,pc,p->',ref[0],ref[0],self.s)
        projection = []
        for m,r in enumerate(self.r):
            w,g,l,n = angular_values(self.y[m]+addition[m],self.geo,r)
            f = l+n
            sw = self.s*self.w[m]
            cost += np.sum((f*f)*sw[:,None])
            if details:
                linear += np.sum((l*l)*sw[:,None])
                transport_cost += np.sum((n*n)*sw[:,None])
                projection.append([np.einsum('ipc,pc,p->i',ref,t,self.s)/sq for t in [f,n,l]])
            if jac:
                # J(delta v,delta p)=L delta v + grad delta p
                #    + delta v dot grad W + W dot grad delta v.
                z = np.einsum('api,pic->apc',B,g)
                z += T*(w[:,1:2]/r)+U*(w[:,2:3]/r)
                A = np.concatenate([z,self.C*(w[:,:1]/r),self.L],axis=0)
                a = (A*np.sqrt(sw)[:,None]).reshape(len(A),-1)
                b = (f*np.sqrt(sw)[:,None]).ravel()
                M = self.small[m]
                mat += M.T@(a@a.T)@M
                rhs += M.T@(a@b)
        if jac:
            return cost,mat,rhs
        if details:
            p = np.array(projection)
            norms = self.w@np.sum(p*p,axis=-1)
            return np.array([cost,linear,transport_cost,sq*norms[0],norms[1],norms[2]]),p
        return cost


def solve_step(H,b,select,pstart):
    """Eliminate pressure by a Schur complement after column scaling."""
    ii = np.flatnonzero(select)
    M = H[np.ix_(ii,ii)]
    s = np.sqrt(M.diagonal())
    assert s.min()>0
    M = M/(s[:,None]*s[None,:])
    y = -b[ii]/s
    j = np.sum(ii<pstart)
    if j<len(ii):
        Q = M[j:,j:]
        L = np.linalg.solve(Q,np.column_stack((M[j:,:j],y[j:])))
        T = M[:j,:j]-M[:j,j:]@L[:,:j]
        q = y[:j]-M[:j,j:]@L[:,j]
        vel = np.linalg.solve(T,q) if j else np.zeros(0)
        delta = np.r_[vel,L[:,j]-L[:,:j]@vel]
    else:
        delta = np.linalg.solve(M,y)
    assert np.max(abs(M@delta-y)) < 1.e-7
    out = np.zeros_like(b)
    out[ii] = delta/s
    return out


def fit(grid,x,select,steps=4):
    _,pstart,n = grid.cut
    for step in range(steps):
        cost,H,b = grid.value(x,jac=True)
        dx = solve_step(H,b,select,pstart)
        predicted = dx@H@dx
        if predicted<1.e-13*cost:
            break
        for tau in [1.,.5,.25,.125,.0625,.03125]:
            new = x+tau*dx
            value = grid.value(new)
            if value<cost:
                x = new
                break
        else:
            break
    return x


def ablation(grid):
    n1,nv,n = grid.cut
    q = grid.choice
    seed = np.zeros(n)
    seed[:n1] = fit_seed(q.edge,q.radial).view(float)
    sel = np.arange(n)
    yield 'unfitted',np.zeros(n)
    keep = (sel<n1)&(sel%2==0)
    _,M,v = grid.value(np.zeros(n),jac=True)
    yield 'cosine_only',solve_step(M,v,keep,nv)
    yield 'radial',seed
    _,H,b = grid.value(seed,jac=True)
    for name,mask in [('radial+pressure',sel>=nv),('free_velocity',sel<nv),
                      ('joint',sel>=0)]:
        x = seed+solve_step(H,b,mask,nv)
        yield name,(x if name=='radial+pressure' else fit(grid,x,mask,3))


def report(grid,solutions):
    print('case, total, linear with pressure, advection, projected total, paired N, paired linear')
    results = {}
    for name,x in solutions.items():
        a,_ = grid.value(x,details=True)
        print(name,*(f'{v:.11g}' for v in a),flush=True)
        results[name] = a
    return results


if __name__=='__main__':
    q = Choice()
    grid = Grid(q)
    print('22-40 common shell. Parameters (primary, secondary, pressure)',np.diff((0,*grid.cut)))
    solutions = dict(ablation(grid))
    report(grid,solutions)
    from pathlib import Path
    import json
    path = Path(__file__).with_name('joint_fit.json')
    path.write_text(json.dumps(dict(choice=vars(q),values={key:x.tolist()
                               for key,x in solutions.items()}),indent=1)+'\n')
    print('Independent grid check')
    check = Grid(q,(52,164,52),84,9,.34)
    results = report(check,solutions)
    assert results['joint'][0] < min(v[0] for name,v in results.items() if name!='joint')
    assert all(np.isfinite(v).all() for v in results.values())
