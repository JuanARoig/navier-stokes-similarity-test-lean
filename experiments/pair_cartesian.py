"""Independent Cartesian derivatives of the new perturbations.
Use solid harmonic polynomials restricted to the unit sphere and the
two vector potentials. No spherical derivative formulas in cart().
"""
from types import SimpleNamespace
from pairs import np,Path,json,k,LO,HI,legval,legder,columns
from baseline import ramp,frame
from pair_check import levels,count,orders,coef


def decode(row):
    nrad = row['count']
    it = iter(np.array(row['x']).reshape(-1,3*nrad))
    for m,ell in row['modes']:
        for n in ((0,2) if not m else (0,-2,2)):
            c = next(it).astype(complex)
            if m or n:
                c += 1j*next(it)
            yield (m,n,ell,c.reshape(3,nrad))


def cart(s,x,terms):
    r = np.linalg.norm(x)
    N = x/r
    z = N[0]+1j*N[1]
    h,d = ramp(r,LO,HI)
    a,b = h*(1-h),(1-2*h)*d
    t = (r-31)/9
    A,V,P = np.zeros(3,complex),np.zeros(3,complex),0j
    for m,n,ell,c,y,dy,dc in terms:
        phase = np.exp(1j*n*k*(s-2*np.log(r)))
        Y = z**m*legval(N[2],y)
        hor = m*z**(m-1)*legval(N[2],y) if m else 0.
        grad = np.array([hor,1j*hor,z**m*legval(N[2],dy)])
        tangent = grad-N*(N@grad)
        cross = np.cross(N,tangent)
        lam = ell*(ell+1)
        poly = legval(t,c.T)
        v,w,p = phase*a*poly
        dv = phase*((b-2j*n*k*a)*poly[0]+a*r/9*legval(t,dc))
        V += v*Y*N+(2*v+dv)/lam*tangent+w*cross
        A -= r*(v/lam*cross+w*Y*N)
        P += p*Y
    return A.real,V.real,P.real


def check(name,raw):
    terms = []
    for m,n,ell,c in raw:
        y = legder(np.eye(ell+1)[-1],m)
        y = y/np.max(abs(y))
        terms.append((m,n,ell,c,y,legder(y),legder(c[0])))
    errors = []
    for j,(r,mu) in enumerate([(25.7,-.13),(27.4,.05),(29.,-.08),(31.,.12),
                                (33.,-.2),(34.5,.08),(35.8,-.09),(37.2,.15)]):
        phi = .063+.724*j
        h = np.sqrt(1-mu*mu)
        x = r*np.array([h*np.cos(phi),h*np.sin(phi),mu])
        tau = 1.1+1.3*j
        s = tau/k+2*np.log(r)
        _,v,_ = cart(s,x,terms)
        g = SimpleNamespace(mu=np.array([mu]),r=np.array([r]))
        z = sum((columns(g,m,n,1,c.shape[1],ell-m)[0]@c.ravel())*np.exp(1j*(m*phi+n*tau))
                for m,n,ell,c,*_ in terms).real
        rot = frame(x)
        refV,refD,refL = z[:3]@rot,rot.T@z[3:12].reshape(3,3)@rot,z[12:]@rot
        nodes = np.arange(-3,4)
        first = np.array([-1,9,-45,0,45,-9,1])/60.
        second = np.array([2,-27,270,-490,270,-27,2])/180.
        hs,hx = .02/k,.012
        dt = first@np.array([cart(s+i*hs,x,terms)[1] for i in nodes])/hs
        D,B,lap,grad = np.zeros((3,3)),np.zeros((3,3)),np.zeros(3),np.zeros(3)
        for l,axis in enumerate(np.eye(3)):
            vals = [cart(s,x+i*hx*axis,terms) for i in nodes]
            B[l] = first@np.array([q[0] for q in vals])/hx
            vel = np.array([q[1] for q in vals])
            D[l] = first@vel/hx
            lap += second@(vel-v)/hx**2
            grad[l] = first@np.array([q[2] for q in vals])/hx
        curl = np.array([B[1,2]-B[2,1],B[2,0]-B[0,2],B[0,1]-B[1,0]])
        L = dt+.5*(v+x@D)-lap+grad
        norm = np.linalg.norm
        errors.append([norm(refV-v),norm(curl-v),norm(v),norm(D-refD),
                       np.trace(D),norm(D),norm(L-refL),norm(L)])
    a,b,c,d,e,f,g,h = np.linalg.norm(errors,axis=0)
    print(name,'velocity, curl, gradient, divergence, linear momentum ratios',a/c,b/c,d/f,e/f,g/h)
    assert max(a/c,b/c,d/f,e/f,g/h)<1.e-6


if __name__=='__main__':
    check('20/39',[(m,n,m+l,c) for (m,n),u in zip(orders,coef)
                   for l,c in enumerate(u.reshape(levels,3,count))])
    for row in json.loads(Path(__file__).with_name('companion_fit.json').read_text()):
        if row['refine'] and len(row['modes'])==2 and not row['guard']:
            check(row['modes'],list(decode(row)))
