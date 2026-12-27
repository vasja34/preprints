"""Dense, dependency-free spectral iteration. Return only independently certified fits."""
from fractions import Fraction as Q
from math import copysign, hypot, isfinite, sqrt
import exact


def root(b, eta):
    exact.check(isfinite(b) and isfinite(eta) and eta > 0, "invalid scalar step")
    d = hypot(b, 2*sqrt(eta))
    return (b/2+d/2) if b >= 0 else eta/(d/2-b/2)


def spectral(a, eta, sweeps=48):
    """Cyclic Jacobi diagonalization followed by a scalar positive root."""
    exact.check(exact.symmetric(a), "spectral input must be symmetric")
    a = [list(map(float, r)) for r in a]
    n = len(a)
    u = exact.eye(n)
    scale = max(1.0, max(abs(t) for r in a for t in r))
    exact.check(isfinite(scale), "nonfinite matrix")
    for _ in range(sweeps):
        changed = False
        for p in range(n):
            for q in range(p+1,n):
                b = a[p][q]
                if abs(b) <= 2e-16*scale:
                    continue
                changed = True
                theta = (a[q][q]-a[p][p])/(2*b)
                t = copysign(1.0, theta)/(abs(theta)+hypot(1, theta))
                c = 1/hypot(1,t)
                s = t*c
                a[p][p] -= t*b
                a[q][q] += t*b
                a[p][q] = a[q][p] = 0.0
                for i in range(n):
                    if i != p and i != q:
                        v,w = a[i][p],a[i][q]
                        a[i][p] = a[p][i] = c*v-s*w
                        a[i][q] = a[q][i] = s*v+c*w
                    v,w = u[i][p],u[i][q]
                    u[i][p],u[i][q] = c*v-s*w,s*v+c*w
        if not changed:
            break
    else:
        raise ArithmeticError("Jacobi sweep budget exhausted")
    diag = [root(a[i][i],eta) for i in range(n)]
    return [[sum(d*(x*y) for d,x,y in zip(diag,r,s)) for s in u] for r in u]


def difference(x, y, c=1):
    return [[a-c*b for a,b in zip(r,s,strict=True)] for r,s in zip(x,y,strict=True)]


def restore(x):
    return spectral(difference(x, exact.turn(x)), 1.0)


def step(x, v, w, lam, y, eta):
    g = exact.force(v,w,lam,y,x)
    # Roundoff in symmetric outer products must not feed an asymmetric eigensolver.
    for i, row in enumerate(g):
        for j in range(i):
            row[j] = g[j][i] = (row[j]+g[j][i])/2
    return spectral(difference(x,g,eta),eta)


def parameters(g, unit, lam, y):
    lam, y = Q(lam), list(map(Q,y))
    exact.admitted(g, unit, lam)
    v, w = exact.design(g, unit)
    exact.check(len(y) == len(v), "wrong reading count")
    c = sum(Q(exact.dot(r,r),a)**2 for r,a in zip(v,w))
    eta = 1/(1+lam*c)
    n = 2*g
    radius = (2*n+lam*exact.dot(y,y))*(n+lam*c)
    initial = n+radius
    envelope = 1+2*radius+n*initial
    return v,w,eta,initial,envelope/(envelope+2*eta)


def trajectory(g, unit, lam, y):
    """The first term is I. Output is provisional until checked with error_sq."""
    y = tuple(y)
    v,w,eta,_,_ = parameters(g,unit,lam,y)
    x = exact.eye(2*g)
    data = list(map(float,y))
    while True:
        yield x
        x = step(x,v,w,float(lam),data,float(eta))


def fit(g, unit, lam, y, tolerance=Q(1,10**7), limit=20000, every=25):
    """No promise that floating arithmetic attains a requested tolerance."""
    y = tuple(map(Q,y))
    tol = Q(tolerance)
    exact.check(tol > 0 and limit >= 0 and every > 0, "invalid stopping rule")
    seq = trajectory(g, unit, Q(lam), y)
    for i in range(limit+1):
        x = next(seq)
        if i % every == 0 or i == limit:
            # Recover the exact binary rationals of this trial, keeping the input exact.
            sq = exact.error_sq(g, unit, lam, y, x)
            if sq <= tol*tol:
                return i,x,sq
    raise ArithmeticError(f"no residual certificate by step {limit}")


def norm(a):
    return sqrt(sum(x*x for r in a for x in r))
