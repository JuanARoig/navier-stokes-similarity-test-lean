"""Independent floating point check by marching the ODE from small r.
No reliance on the dyadic polynomial integral or its large alternating terms.
"""
from math import pi

k = 50*pi/9


def solution(panels,order,record=None):
    dt = 1/panels
    # Start the regular solution at r=1. Its integral below 1 is negligible.
    c = complex(40**-19)
    z,v = c,19*c
    for i in range(1,30):
        c *= -(i+9.5-1j*k)/(2*i*(2*i+39))
        z += c
        v += (19+2*i)*c
    I = 0.
    for j in range(39*panels):
        r = 1+j*dt
        if r==22:
            I22 = I
        # Ascending Taylor coefficients of a z''+b z'+c z=0 around r.
        a = [r*r,2*r,1]
        b = [2*r+r**3/2,2+1.5*r*r,1.5*r,.5]
        c = [(1-1j*k)*x for x in a]
        c[0] -= 380
        d = [z,v]
        for n in range(order-1):
            u = sum(a[l]*(n-l+2)*(n-l+1)*d[n-l+2] for l in range(1,min(2,n)+1))
            u += sum(b[l]*(n-l+1)*d[n-l+1] for l in range(min(n,3)+1))
            u += sum(c[l]*d[n-l] for l in range(min(n,2)+1))
            d.append(-u/(a[0]*(n+2)*(n+1)))
        if record is not None:
            record.append(d)
        z = sum(q*dt**i for i,q in enumerate(d))
        v = sum(i*q*dt**(i-1) for i,q in enumerate(d) if i)
        w = [r*d[0]]+[r*d[i]+d[i-1] for i in range(1,len(d))]+[d[-1]]
        w = [q*dt**i for i,q in enumerate(w)]
        I += dt*sum((x*y.conjugate()).real/(i+l+1) for i,x in enumerate(w) for l,y in enumerate(w))
    # Exterior amplitude, in shifted time so exp(i*tau)=1 at r=40.
    f = 0j
    df = 0j
    a = 1.
    for j in range(11):
        p = -1-2*j-2j*k
        f += a/40
        df += p*a/1600
        a *= (380-p*(p+1))/(1600*(j+1))
    B = 1600*((v+20*z)*f-z*df)
    return B,I,I-I22,abs(B)**2/I,abs(B)**2/(I-I22)


if __name__=='__main__':
    for p,n in [(8,32),(16,34),(32,36)]:
        print(p,n,solution(p,n),flush=True)
