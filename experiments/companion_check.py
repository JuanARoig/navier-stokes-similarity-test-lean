"""Rebuild the exact nonlinear response of the saved companion trials."""
from types import SimpleNamespace
from pairs import Path,json,np,Grid,angular_values,columns


def evaluate(grid,data):
    # Contract with coefficients before introducing the longitude and time.
    L = data['count']
    x = iter(np.array(data['x']).reshape(-1,3*L))
    terms = []
    for m,ell in data['modes']:
        for n in ((0,2) if m==0 else (0,-2,2)):
            c = next(x).astype(complex)
            if m or n:
                c += 1j*next(x)
            ph = np.exp(1j*(m*grid.a[:,None]/19+n*grid.t))
            terms.append((m,ell,n,c,ph))
    assert next(x,None) is None
    for start in range(0,len(grid.r),24):
        chunk = SimpleNamespace(r=grid.r[start:start+24],mu=grid.mu)
        arr = []
        for m,ell,n,c,_ in terms:
            z = columns(chunk,m,n,1,L,ell-abs(m))@c
            arr.append(z.reshape(len(chunk.r),len(grid.mu),15))
        for y in zip(*arr):
            yield sum((p[None,:,:,None]*v[:,None,None,:]).real
                      for v,(*_,p) in zip(y,terms)).reshape(-1,15)


def adv(a,b):
    return np.einsum('pi,pij->pj',a,b)


def check(grid,data):
    coeff = np.zeros(5)
    J,base,N,selfN,cross,div,proj = 0.,0j,0j,0j,0j,0.,0.
    for i,z in enumerate(evaluate(grid,data)):
        w,g,l,n = angular_values(grid.y[i],grid.geo,grid.r[i])
        U,D,L = z[:,:3],z[:,3:12].reshape(-1,3,3),z[:,12:]
        div = max(div,np.max(abs(np.trace(D,axis1=1,axis2=2))))
        F = l+n
        T = adv(w,D)+adv(U,g)
        H = L+T
        Q = adv(U,D)
        nl = adv(w+U,g+D)
        E = l+L+nl
        def ip(a,b):
            vals = np.sum(a*b,axis=-1).reshape(len(grid.mu),-1)
            return grid.weights[i]@vals.mean(-1)
        def test(y):
            return 2*grid.dual[i]*ip(y,grid.test)
        J += ip(E,E)
        proj += abs(ip(E,grid.test))**2/ip(grid.test.conj(),grid.test).real*2
        coeff += np.array([ip(F,F),2*ip(F,H),ip(H,H)+2*ip(F,Q),2*ip(H,Q),ip(Q,Q)])
        base += test(n)
        cross += test(T)
        selfN += test(Q)
        N += test(nl)
    err = abs(N-base-complex(*data['delta']))
    print('refined',data['refine'],'modes',data['modes'],'guard',data['guard'],'half',data.get('half',False))
    print('full cost',J,'projected',proj,'moment',N,'gain',N-base)
    print('cost coefficients',coeff.tolist())
    print('max divergence',div,'self moment',abs(selfN),'prediction error',err)
    assert abs(N-base-cross)<1.e-15 and abs(selfN)<1.e-16 and div<1.e-12
    assert abs(J-sum(coeff))<1.e-9 and err<2.e-11
    assert J<231.92462 and N.real< -2.0019e-6
    if data.get('half'):
        assert J<coeff[0]-.0022 and N.real<base.real-.000000533 and abs(N.imag)<abs(base.imag)
        # Convert the measured coefficients back to the full direction.
        _,a,c,d,e = coeff*2.**np.arange(5)
        assert abs(a)<.03 and c>.02 and abs(d)<4.e-8 and e>1.e-12
        assert a<-.01982 and c<.03083 and d<3.e-8 and e<2.e-12
    return np.array([J,proj,N,*coeff])


if __name__=='__main__':
    rows = json.loads(Path(__file__).with_name('companion_fit.json').read_text())
    # Include a genuine descent step from the refined background itself.
    trial = next(d for d in rows if d['modes']==[[0,10],[0,6]] and d['refine'])
    half = dict(trial,x=(.5*np.array(trial['x'])).tolist(),
                delta=(.5*np.array(trial['delta'])).tolist(),half=True)
    rows.append(half)
    for refined in (False,True):
        trials = [row for row in rows if row['refine']==refined]
        grid = Grid((38,134,38),80,9,.28,refined)
        results = [check(grid,row) for row in trials]
        del grid
        fine = Grid((61,190,61),96,11,.39,refined)
        for i,d in enumerate(trials):
            if len(d['modes'])==2 or d['modes']==[[38,38]]:
                delta = abs(check(fine,d)-results[i])
                print('largest grid difference',max(delta))
                assert max(delta)<1.e-7
        del fine
