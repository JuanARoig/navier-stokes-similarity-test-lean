"""Two azimuthal orders in one nontrivial character of C19.
Numerical generalized Rayleigh quotients. See ../PAIRS.md for conventions.
"""
import json
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import leggauss,legder,legval
from joint import (integrate_grid,matrices,geometry,angular_values,window,poly_basis,
                   product,phase_derivatives,angular,k,LO,HI,carrier,fit_seed,main_operator)
from baseline import choice,coef,a as old_seed
from dual_check import solution


def background(r,refine=False):
    y,D,_,_,_ = matrices(r,choice)
    y += D@coef
    if refine:
        b = (carrier(r,64,.0002)@fit_seed(.0002,64) -
             carrier(r,choice.radial,choice.edge)@old_seed)
        change = np.stack([b[0],b[1],main_operator(r,b)],axis=1)
        y[:,:,0] += change.real
        y[:,:,1] += change.imag
    return y


class Grid:
    def __init__(self,nr=(8,52,8),nm=30,nq=6,shift=.13,refine=False):
        self.r,w = integrate_grid(choice.edge,nr)
        if refine:
            # Split again at both narrower primary cutoffs.
            l,u = LO+.0002,HI-.0002
            edges = [LO,l,LO+choice.edge,HI-choice.edge,u,HI]
            rows = []
            for lo,hi,n in zip(edges,edges[1:],[nr[0],8,nr[1],8,nr[-1]]):
                x,z = leggauss(n)
                rows.append(np.array([(lo+hi+x*(hi-lo))/2,z*(hi-lo)/2]))
            self.r,w = np.hstack(rows)
        r = self.r
        self.y = background(r,refine)
        self.mu,v = leggauss(nm)
        self.a = 2*np.pi*(np.arange(nq)+shift)/nq
        self.t = self.a+.84+shift
        self.geo = geometry(self.mu,self.a,self.t)
        self.weights = np.outer(w*r*r,2*np.pi*v)
        A = angular(self.mu,self.a)[0][0]
        sq = 2*np.pi*v@(A*A).sum(-1).mean(-1)
        rec = []
        B = solution(16,34,rec)[0]
        j = np.floor((r-1)*16).astype(int)
        Z = np.polynomial.polynomial.polyval(r-1-j/16,np.asarray(rec)[j].T,tensor=False)
        self.dual = Z*np.exp(-2j*k*np.log(r/HI))/B
        self.test = (A[:,:,None,:]*np.exp(-1j*self.t[:,None])/sq).reshape(-1,3)

    def forms(self):
        assert len(self.t)>=7
        # Local vector z=(U, grad U, linear residual without transport).
        # Average over alpha=19 phi, tau, keeping just the coefficients
        # needed for same-order products and for the two possible beats.
        nm,nq = len(self.mu),len(self.t)
        modes = np.exp(1j*(self.a[:,None]+np.array([1,-1])[:,None,None]*self.t))
        phase = np.vstack([np.ones(nq*nq),modes.reshape(2,-1),np.tile(np.exp(2j*self.t),nq)])/(nq*nq)
        M = np.empty((4,len(self.r),nm,15,15),complex)
        K = np.empty((2,len(self.r),nm,3),complex)
        for i,r in enumerate(self.r):
            w,g,l,n = angular_values(self.y[i],self.geo,r)
            A = np.zeros((len(w),3,15))
            A[:,:,:3] = g.transpose(0,2,1)
            A[:,:,12:] = np.eye(3)
            for j in range(3):
                A[:,:,3+3*j:6+3*j] = w[:,j,None,None]*np.eye(3)
            R = .5*(A.transpose(0,2,1)@A)
            for j in range(3):
                R[:,j,3+3*j:6+3*j] += .5*(l+n)
                R[:,3+3*j:6+3*j,j] += .5*(l+n)
            M[:,i] = np.einsum('mkij,ak->amij',R.reshape(nm,-1,15,15),phase)*self.weights[i,:,None,None]
            T = (self.dual[i]*self.test).real
            K[:,i] = np.einsum('mkj,ak->amj',T.reshape(nm,-1,3),phase[1:3])*self.weights[i,:,None]
        self.M = M.reshape(4,-1,15,15)
        self.K = K.reshape(2,-1,3)


def shapes(mu,m,ell):
    """Radial, gradient, toroidal vector harmonics and frame derivatives."""
    p = abs(m)
    h = np.sqrt(1-mu**2)
    pol = legder(np.eye(ell+1)[-1],p)
    pol /= np.max(abs(pol))
    v = h**p*legval(mu,pol)
    u = p*mu*h**(p-1)*legval(mu,pol)-h**(p+1)*legval(mu,legder(pol))
    uu = -mu/h*u+(m*m/h**2-ell*(ell+1))*v
    b = 1j*m*v/h
    ub = 1j*m*(u/h-mu*v/h**2)
    z = np.zeros_like(mu)
    val = np.array([[v,z,z],[z,u,b],[z,-b,u]],complex).transpose(2,0,1)
    th = np.array([[u,z,z],[z,uu,ub],[z,-ub,uu]],complex).transpose(2,0,1)
    ph = 1j*m*val
    th[:,:,0] -= val[:,:,1]
    th[:,:,1] += val[:,:,0]
    ph[:,:,0] -= h[:,None]*val[:,:,2]
    ph[:,:,1] -= mu[:,None]*val[:,:,2]
    ph[:,:,2] += h[:,None]*val[:,:,0]+mu[:,None]*val[:,:,1]
    return val,th,ph/h[:,None,None]


def columns(grid,m,n,levels,count,start=0):
    r = grid.r
    rr = r[:,None]
    cut = window(r,LO,HI)
    rest = -cut.copy()
    rest[0] += 1
    a = phase_derivatives(product(product(cut,rest)[:,:,None],poly_basis(r,count)),n)
    drift = .5+1j*n*k
    cols = []
    for ell in range(abs(m)+start,abs(m)+start+levels):
        lam = ell*(ell+1)
        b = (2*a[:3]+a[1:])/lam
        v,d,l = np.zeros((3,len(r),3,3*count),complex)
        pol,tor,pre = slice(count),slice(count,2*count),slice(2*count,None)
        v[:,0,pol],d[:,0,pol] = a[0],a[1]
        v[:,1,pol],d[:,1,pol] = b[0],b[1]
        v[:,2,tor],d[:,2,tor] = a[0],a[1]
        l[:,0,pol] = drift*a[0]+.5*a[1]-(a[2]+a[1]-(lam+2)*a[0]+2*lam*b[0])/rr**2
        l[:,1,pol] = drift*b[0]+.5*b[1]-(b[2]+b[1]-lam*b[0]+2*a[0])/rr**2
        l[:,2,tor] = drift*a[0]+.5*a[1]-(a[2]+a[1]-lam*a[0])/rr**2
        l[:,0,pre],l[:,1,pre] = a[1]/rr,a[0]/rr
        val,th,ph = shapes(grid.mu,m,ell)
        def expand(V,B):
            return np.einsum('rsc,msj->rmjc',V,B)
        grad = np.stack([expand(d,val),expand(v,th),expand(v,ph)],axis=2)/r[:,None,None,None,None]
        assert np.max(abs(np.trace(grad,axis1=2,axis2=3))) < 5.e-12
        cols.append(np.concatenate([expand(v,val),grad.reshape(len(r),len(grid.mu),9,-1),
                                    expand(l,val)],axis=2))
    return np.concatenate(cols,axis=3).reshape(-1,15,levels*3*count)


def gram(U,V):
    return U.reshape(-1,U.shape[-1]).conj().T@V.reshape(-1,V.shape[-1])


def pencil(grid,U,V,sign):
    i = 0 if sign==1 else 1
    C = gram(U,grid.M[i+1]@V)
    G = np.block([[gram(U,grid.M[0]@U),C],[C.conj().T,gram(V,grid.M[0]@V)]])
    # Only the cross term contributes to the target (19,1).
    t = grid.K[i]
    W = np.zeros_like(V[:,:12])
    W[:,:3] = .5*np.einsum('pj,pijc->pic',t,V[:,3:12].reshape(len(V),3,3,-1))
    W[:,3:] = (.5*t[:,None,:,None]*V[:,:3,None,:]).reshape(len(V),9,-1)
    K = np.zeros_like(G)
    size = C.shape[0]
    K[:size,size:] = gram(U[:,:12],W)
    K[size:,:size] = K[:size,size:].conj().T
    length = np.sqrt(G.diagonal().real)
    assert np.max(abs(G-G.conj().T)/np.outer(length,length)) < 1.e-11
    return (G+G.conj().T)/2,K


def optimal(G,K):
    scale = np.sqrt(G.diagonal().real)
    H = G/np.outer(scale,scale)
    low = np.linalg.eigvalsh(H)[0]
    assert low>0, low
    C = np.linalg.solve(np.linalg.cholesky(H),np.diag(1/scale))
    vals,vecs = np.linalg.eigh(C@K@C.conj().T)
    x = C.conj().T@vecs[:,0]
    assert abs(x.conj()@G@x-1)<1.e-8
    assert abs(x.conj()@K@x-vals[0])<1.e-11
    return -float(vals[0]),float(low),x


def search(grid,orders,times,levels,count):
    best = []
    for m in orders:
        assert m%19
        for n in times:
            U = columns(grid,m,n,levels,count)
            for s in (1,-1):
                if n+s not in times:
                    continue
                V = columns(grid,m+19,n+s,levels,count)
                G,K = pencil(grid,U,V,s)
                eff,low,x = optimal(G,K)
                best.append((eff,(m,n,s),low,x))
                del V
            del U
    best.sort(key=lambda z:-z[0])
    print('tested',len(best),'levels',levels,'radial',count,
          'least scaled eigenvalue',min(z[2] for z in best))
    for eff,(m,n,s),low,x in best[:8]:
        print((m,n),(m+19,n+s),'efficiency',eff,'smallest',low)
    return best


def double_side(grid,m,L,N,pressure=True):
    """Same two azimuthal orders, with both time sidebands for the first."""
    def get(a,b):
        T = columns(grid,a,b,L,N)
        if pressure:
            return T
        return T[:,:,np.arange(T.shape[-1])//N%3!=2]
    U,V = get(m,-1),get(m+19,0)
    G,K = pencil(grid,U,V,1)
    W = get(m,1)
    H,D = pencil(grid,W,V,-1)
    size = U.shape[-1]
    i,j = slice(size),slice(size,None)
    E = gram(U,grid.M[3]@W)
    R = np.block([[G[i,i],E,G[i,j]],[E.conj().T,H[i,i],H[i,j]],[G[j,i],H[j,i],G[j,j]]])
    Z = np.zeros_like(E)
    T = np.block([[Z,Z,K[i,j]],[Z,Z,D[i,j]],[K[j,i],D[j,i],Z]])
    eff,low,x = optimal(R,T)
    if not pressure:
        full = np.zeros((3,L,3,N),complex)
        full[:,:,:2] = x.reshape(3,L,2,N)
        x = full.ravel()
    return eff,low,x


def run():
    g = Grid(nq=7)
    g.forms()
    orders = list(range(-18,-9))+list(range(1,19))+list(range(20,38))
    print('Original background')
    search(g,orders,range(-2,3),3,4)
    del g
    print('Refined primary, both sidebands')
    trials = orders+list(range(-37,-19))
    for L,N,nm,nr in [(3,4,36,60),(4,8,54,82)]:
        g = Grid((8,nr,8),nm,7,.18,True)
        g.forms()
        ranking = []
        for m in trials:
            eff,low,x = double_side(g,m,L,N)
            ranking.append((eff,m,low,x))
        ranking.sort(key=lambda row:-row[0])
        print('tested',len(trials),'levels',L,'radial',N,'least scaled eigenvalue',
              min(row[2] for row in ranking))
        for eff,m,low,_ in ranking[:8]:
            print(m,m+19,eff,low)
        # Refine leaders and include their neighbors on either side.
        trials = sorted({m+d for _,m,_,_ in ranking[:8] for d in (-2,-1,0,1,2) if (m+d)%19})
        eff,m,low,x = ranking[0]
        print('winning pair without new pressure',double_side(g,m,L,N,False)[0])
        U,V = columns(g,m,-1,L,N),columns(g,m+19,0,L,N)
        print('winning pair with one sideband',optimal(*pencil(g,U,V,1))[0])
        del U,V,g
    data = dict(levels=L,count=N,orders=[[m,-1],[m,1],[m+19,0]],efficiency=eff,
                real=x.real.tolist(),imag=x.imag.tolist())
    Path(__file__).with_name('pair_fit.json').write_text(json.dumps(data,indent=1)+'\n')


if __name__=='__main__':
    run()
