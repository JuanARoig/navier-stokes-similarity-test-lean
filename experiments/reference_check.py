"""Verify the two comparison rows with full and projected shell quadrature."""
from pairs import Grid,angular_values,np


def check(refine):
    g = Grid((61,190,61),96,11,.39,refine)
    J,M,B,norm = 0.,0j,0j,0.
    for i,r in enumerate(g.r):
        _,_,linear,n = angular_values(g.y[i],g.geo,r)
        def integral(y):
            return g.weights[i]@y.reshape(len(g.mu),-1).mean(-1)
        def test(field):
            return 2*g.dual[i]*integral(np.sum(field*g.test,axis=-1))
        J += integral(((linear+n)**2).sum(-1))
        M += test(n)
        B += test(linear)
        norm += abs(g.dual[i])**2*g.weights[i].sum()/(4*np.pi)
    print('refined',refine,'full cost',J,'normalized advection',M)
    print('boundary discrepancy',abs(B-1),'boundary norm ratio',1/norm)
    expected = 231.9108574413 if refine else 231.9246204337
    target = -2.001530987e-6-1.148626090e-5j if refine else -2.001947744e-6-1.148646078e-5j
    assert abs(J-expected)<1.e-7 and abs(M-target)<1.e-13
    assert abs(B-1)<1.e-6 and 351.108<1/norm<351.109


if __name__=='__main__':
    check(False)
    check(True)
