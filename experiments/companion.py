"""Optimize the interaction of the existing order 19 with another harmonic.
The primary and the other background modes remain fixed in each solve.
"""
from pairs import Grid,columns,np,angular_values,json,Path


def design(grid,m,ell,count):
    """Real columns of the mode with degree ell and azimuthal order m."""
    times = (0,2) if m==0 else (0,-2,2)
    phases = np.array([np.exp(1j*(m*grid.a[:,None]/19+n*grid.t)) for n in times])
    rlen,nm = len(grid.r),len(grid.mu)
    raw = [columns(grid,m,n,1,count,ell-abs(m)).reshape(rlen,nm,15,-1) for n in times]
    for i in range(rlen):
        parts = []
        for n,p,c in zip(times,phases,raw):
            z = p[None,:,:,None,None]*c[i,:,None,None,:,:]
            parts.append(z.real)
            if m or n:
                parts.append(-z.imag)
        yield np.concatenate(parts,axis=-1).reshape(nm*grid.a.size*grid.t.size,15,-1)


def normal(grid,options,count):
    H,b,K = 0.,0.,0.
    tables = [design(grid,m,ell,count) for m,ell in options]
    for i,parts in enumerate(zip(*tables)):
        T = np.concatenate(parts,axis=-1) if len(parts)>1 else parts[0]
        cols = T.shape[-1]
        w,g,l,n = angular_values(grid.y[i],grid.geo,grid.r[i])
        s = np.repeat(grid.weights[i],len(grid.t)**2)/(len(grid.t)**2)
        A = np.zeros((len(w),3,12))
        A[:,:,:3] = g.transpose(0,2,1)
        for j in range(3):
            A[:,:,3+3*j:6+3*j] = w[:,j,None,None]*np.eye(3)
        jac = A@T[:,:12]
        K += (2*grid.dual[i]*(s[:,None]*grid.test).ravel())@jac.reshape(-1,cols)
        jac += T[:,12:]
        jac = (jac*np.sqrt(s[:,None,None])).reshape(-1,cols)
        H += jac.T@jac
        b += ((l+n)*np.sqrt(s[:,None])).ravel()@jac
    return H,b,K


def choose(H,b,K,extra,guard=False):
    """Minimize the signed cross term over the linearized cost ellipsoid."""
    scale = np.sqrt(H.diagonal())
    A = H/np.outer(scale,scale)
    u,v = (np.linalg.solve(A,np.array([b,K.real]).T/scale[:,None])/scale[:,None]).T
    free = b@u
    gain = K.real@v
    assert gain>0
    x = -u-np.sqrt((extra+free)/gain)*v
    if guard and (K@x).imag < 0:
        # Project onto zero imaginary change in the H metric.
        w = np.linalg.solve(A,K.imag/scale)/scale
        u -= w*(K.imag@u)/(K.imag@w)
        v -= w*(K.imag@v)/(K.imag@w)
        x = -u-np.sqrt((extra+b@u)/(K.real@v))*v
        assert abs((K@x).imag)<1.e-12
    assert abs(x@H@x+2*b@x-extra)<1.e-8
    return x,K@x,free


def candidate(grid,options,count,extra):
    results = []
    for m,ell in options:
        H,b,K = normal(grid,[(m,ell)],count)
        x,change,free = choose(H,b,K,extra)
        print('m,ell',m,ell,'linearized reserve',free,'moment change',change)
        results.append((float(change.real),m,ell,x))
    return sorted(results,key=lambda y:y[0])


def run():
    print('Screen on refined primary')
    g = Grid((5,48,5),32,7,.12,True)
    options = [(0,l) for l in range(1,11)]+[(38,l) for l in range(38,44)]
    candidate(g,options,5,.012)
    print('Refit, imaginary change constrained to be nonnegative when guarded')
    data = []
    for refine,extra in [(False,-.002),(True,.011)]:
        grid = Grid((6,72,6),48,9,.21,refine)
        for modes in [[(0,6)],[(38,38)],[(0,10)],[(0,10),(0,6)],[(0,10),(38,38)]]:
            if not refine and (0,10) not in modes:
                continue
            H,b,K = normal(grid,modes,8)
            for guard in [False,True]:
                x,change,free = choose(H,b,K,extra,guard)
                if guard and choose(H,b,K,extra)[1].imag>=0:
                    continue
                print(refine,modes,'guard',guard,'extra',extra,'free',free,'predicted',change)
                data.append(dict(refine=refine,modes=modes,count=8,guard=guard,extra=extra,
                                 delta=[change.real,change.imag],x=x.tolist()))
    Path(__file__).with_name('companion_fit.json').write_text(json.dumps(data,indent=1)+'\n')


if __name__=='__main__':
    run()
