"""Recompute costs and moments, including a direct 19-sector integration.
No normal matrices or optimization are used in this check.
"""
from types import SimpleNamespace
import numpy as np
from pairs import Path,json,Grid,columns,angular_values


data = json.loads(Path(__file__).with_name('pair_fit.json').read_text())
orders = data['orders']
levels,count = data['levels'],data['count']
coef = (np.array(data['real'])+1j*np.array(data['imag'])).reshape(len(orders),-1)
assert len({m%19 for m,n in orders})==1 and orders[0][0]%19


def field(grid):
    # Evaluate radial and polar tables in blocks to bound working memory.
    for first in range(0,len(grid.r),12):
        chunk = SimpleNamespace(r=grid.r[first:first+12],mu=grid.mu)
        values = [(columns(chunk,m,n,levels,count)@c).reshape(len(chunk.r),len(grid.mu),15)
                  for (m,n),c in zip(orders,coef)]
        for modes in zip(*values):
            yield np.array(modes)


def measure(grid,t=None):
    # With a nonzero t, also sum the physical, real trial directly.
    J,c,d,N,K = 0.,0.,0.,0j,0j
    direct,moment,div = 0.,0j,0.
    angles = np.array([np.exp(1j*(m*grid.a[:,None]/19+n*grid.t)) for m,n in orders])
    for i,modes in enumerate(field(grid)):
        w,g,l,n = angular_values(grid.y[i],grid.geo,grid.r[i])
        F = l+n
        def integral(x):
            return grid.weights[i]@x.reshape(len(grid.mu),-1).mean(-1)
        def transfer(x):
            return 2*grid.dual[i]*integral(np.sum(x*grid.test,axis=-1))
        def inner(a,b):
            return np.sum(a.conj()*b,axis=-1).real
        def adv(a,b):
            return np.einsum('pi,pij->pj',a,b)
        y = np.einsum('uat,umj->matj',angles,modes).reshape(-1,15)
        U,D,L = y[:,:3],y[:,3:12].reshape(-1,3,3),y[:,12:]
        div = max(div,np.max(abs(np.trace(D,axis1=1,axis2=2))))
        H = L+adv(w,D)+adv(U,g)
        S,Q = .5*adv(U.conj(),D).real,.5*adv(U,D)
        J += integral(inner(F,F))
        c += integral(.5*inner(H,H)+2*inner(F,S))
        d += integral(inner(S,S)+.5*inner(Q,Q))
        N += transfer(n)
        K += transfer(S)
        if t is not None:
            # Rebuild exp(i m phi) for each order at all actual longitudes.
            for j in range(19):
                phi = (grid.a+2*np.pi*j)/19
                ph = np.array([np.exp(1j*(m*phi[:,None]+h*grid.t)) for m,h in orders])
                z = t*np.einsum('uat,umj->matj',ph,modes).real.reshape(-1,15)
                nl = adv(w+z[:,:3],g+z[:,3:12].reshape(-1,3,3))
                E = l+z[:,12:]+nl
                direct += integral(inner(E,E))/19
                moment += transfer(nl)/19
    print('nodes',len(grid.r),len(grid.mu),len(grid.t),'divergence increment max',div)
    print('J0,c,d',J,c,d,'N0,K',N,K)
    assert div < 1.e-12 and d>0
    assert abs(c-1)<2.e-6 and abs(K.real+data['efficiency'])<1.e-11
    if t is not None:
        print('direct at t',t,'J',direct,'N',moment)
        print('absolute discrepancies',abs(direct-(J+c*t*t+d*t**4)),abs(moment-(N+t*t*K)))
        assert abs(direct-(J+c*t*t+d*t**4))<2.e-9 and abs(moment-(N+t*t*K))<1.e-14
    return np.array([J,c,d,N,K])


def check():
    print('Fourier indices',orders)
    y = measure(Grid((40,140,40),80,9,.31,True),.115)
    z = measure(Grid((62,206,62),98,11,.42,True))
    print('quadrature differences',abs(y-z))
    assert np.max(abs(y-z))<2.e-6
    J,c,d = z[:3].real
    N,K = z[3:]
    for a in [.115**2,2*.1/(c+np.sqrt(c*c+4*d*.1)),2/(c+np.sqrt(c*c+4*d)),
              -(1+N.real)/K.real]:
        print('t^2',a,'J',J+a*c+a*a*d,'N',N+a*K,'relative mismatch',abs(1+N+a*K))
    assert J+.115**2*c+.115**4*d<231.9242 and (N+.115**2*K).real < -2.08e-6


if __name__=='__main__':
    check()
