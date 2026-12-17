"""Test a degree 19 interaction using the exact latitude coefficients.
No numerical angular quadrature or angular differentiation for the moment.
"""
from pairs import np,json,Path,Grid,window,LO,HI,product,poly_basis,phase_derivatives

ratio = {6:(-6103/35260,6783/1763),10:(-29835/580027,1918620/580027)}


def check(grid,data):
    r = grid.r
    w = grid.weights.sum(1)/(4*np.pi)
    cut = window(r,LO,HI)
    rest = -cut.copy()
    rest[0] += 1
    basis = product(product(cut,rest)[:,:,None],poly_basis(r,data['count']))
    f,df = (grid.y[:,:2,0]+1j*grid.y[:,:2,1]).T
    z = np.array(data['x']).reshape(2,3,3,-1)
    total = 0j
    for (m,ell),c in zip(data['modes'],z):
        assert m==0
        I,T = ratio[ell]
        moment = 0j
        for n,cc in [(0,c[0]),(2,c[1]+1j*c[2])]:
            a,da = (phase_derivatives(basis,n)@cc[0])[:2]
            b = (2*a+da)/(ell*(ell+1))
            F,D = (f,df) if not n else (.5*f.conj(),.5*df.conj())
            moment += (w*grid.dual/r)@(I*(D+F)*a+T*F*b)
        print('degree',ell,'normalized interaction',moment)
        total += moment
    delta = complex(*data['delta'])
    print('sum',total,'discrepancy from fitted prediction',abs(total-delta))
    assert abs(total-delta)<1.e-14


if __name__=='__main__':
    for row in json.loads(Path(__file__).with_name('companion_fit.json').read_text()):
        if row['modes']==[[0,10],[0,6]]:
            print('refined primary',row['refine'])
            check(Grid((48,170,48),4,3,refine=row['refine']),row)
