"""Direct finite models of the experiments in Sections 7–19 of Survival.

Only the Python standard library is required. Lengths count base-p digits.
Mixed curves use four equal parts. Distances from midpoints use eighths.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import os
import subprocess


def log_count(n, p):
    """The integer logarithm, rejecting a non-power rather than rounding."""
    if n < 1 or p < 2:
        raise ValueError("Positive count and base greater than one required")
    d = 0
    while n > 1:
        n, rem = divmod(n, p)
        if rem:
            raise ArithmeticError("A group size is not a prime power")
        d += 1
    return d


@lru_cache(maxsize=None)
def digits(p, n, k):
    return log_count(len({x % (p**k) for x in range(p**n)}), p)


@lru_cache(maxsize=None)
def image(p, a, b, slope, k):
    """List all images in Z/(p^b) and project to the observed window."""
    source, modulus = p**a, p**b
    if slope * source % modulus:
        raise ValueError("The slope fails to descend to the source group")
    seen = {(slope*x % modulus) % (p**k) for x in range(source)}
    return log_count(len(seen), p)


def curve(p, h, t, k, part, moving=True):
    """Two receiving groups, or just one host and a possibly dead image."""
    if not (0 <= t <= h and 0 <= part <= 4 and h >= 1 and k >= 0):
        raise ValueError("Choose an admissible block")
    m = digits(p, h, k)
    if moving:
        early = image(p, h, h+t, p**t, k)
        late = image(p, h, 2*h, p**h, k)
        size = digits(p, h+t, k)+digits(p, 2*h, k)
        through = early + late
        new = size - through
        # Compute the quotient independently by listing cosets of each slope.
        quotient = [len({x % (p**u) for x in range(p**min(k,h+u))}) for u in (t,h)]
        assert log_count(quotient[0]*quotient[1],p) == new
        assert new == digits(p, t, k) + m
        current = (4-part)*early+part*late
        return (m,2*m,size,m,m,new,m,through,early,late,current)
    hit = image(p, h, h, p**t, k)
    empty = image(p, h, h, 0, k)
    return (m,2*m,m,m,m,0,m,m,empty,hit,(4-part)*empty+part*hit)


def block_rows():
    for p, maximum in [(2,5),(3,3),(5,2)]:
        for h in range(1,maximum+1):
            for t in range(h+1):
                for moving in [True,False]:
                    for part in range(5):
                        last = (0,)*11
                        for k in range(1,2*h+2):
                            row = curve(p,h,t,k,part,moving)
                            step = row[-1]-last[-1]
                            room = row[7]-last[7]
                            guess8 = 4*room
                            err8 = abs(2*step-guess8)
                            assert 0 <= step <= 4*room
                            yield ("pair" if moving else "line",p,h,t,part,k,*row,step,guess8,err8)
                            last = row


def chain(a,b,c,t,u):
    """Independent residue enumeration for arbitrary composable cyclic arrows."""
    p = 2
    if not (t+a >= b and u+b >= c):
        raise ValueError("A map is not well defined on these residues")
    F,G = 2**t,2**u
    N = max(a,b,c)+1
    previous = (0,)*6
    layers = []
    for k in range(1,N+1):
        target = 2**k
        first = {x*F % (2**b) for x in range(2**a)}
        m2 = {x % target for x in range(2**b)}
        m3 = {x % target for x in range(2**c)}
        f = {x % target for x in first}
        g = {(x*G % (2**c)) % target for x in range(2**b)}
        gf = {(x*G % (2**c)) % target for x in first}
        record = tuple(log_count(n,p) for n in
                       (len(m3),len(m2)//len(f),len(m3)//len(g),len(g),len(gf),len(f)))
        layers.append(tuple(x-y for x,y in zip(record,previous)))
        previous = record
    _,c2,c3,j,total,_ = previous
    price = a+c2+c3
    lo,hi = max(0,a+c-price),min(a,c)
    errors = [0,0]
    for m,e2,e3,room,old,_ in layers:
        assert 0 <= old <= room == m-e3
        estimates2 = [room,2*max(0,min(room,m-e2))]
        for i,value in enumerate(estimates2):
            errors[i] += abs(value-2*old)
    use = int(j > 2*(c3+b-j))
    assert lo <= total <= hi and 2*(hi-lo) <= price
    assert errors[0] <= j and errors[1] <= 2*(c3+b-j)
    assert 3*errors[use] <= 2*price
    return (price,c2,c3,j,total,lo,hi,*errors,use)


def chain_rows():
    for a,b,c in product(range(5),repeat=3):
        for t in range(max(0,b-a),b+1):
            for u in range(max(0,c-b),c+1):
                yield ("chain",a,b,c,t,u,*chain(a,b,c,t,u))


def best_flow(supply, demands, values):
    """Maximum weight transportation with forbidden edges.

    Residual reverse edges undo previous assignments. Augment along a
    highest-value path until all the integer margins have been met.
    """
    n,m = len(supply),len(demands)
    count = n+m+2
    source,sink = n+m,n+m+1
    graph = [[] for _ in range(count)]

    def connect(i,j,cap,value):
        forward = [j,cap,value,len(graph[j])]
        backward = [i,0,-value,len(graph[i])]
        graph[i].append(forward)
        graph[j].append(backward)

    need = sum(supply)
    if need != sum(demands):
        raise ValueError("Unbalanced margins")
    for j,cap in enumerate(supply):
        connect(source,j,cap,0)
    for i,row in enumerate(values):
        connect(n+i,sink,demands[i],0)
        for j,gain in row.items():
            connect(j,n+i,need,gain)
    result = 0
    while need:
        parent = [None]*count
        dist = [None]*count
        dist[source] = 0
        for _ in range(count-1):
            changed = False
            for i,edges in enumerate(graph):
                if dist[i] is None:
                    continue
                for number,(j,cap,value,_) in enumerate(edges):
                    if cap and (dist[j] is None or dist[i]+value > dist[j]):
                        dist[j] = dist[i]+value
                        parent[j] = (i,number)
                        changed = True
            if not changed:
                break
        if dist[sink] is None:
            raise ValueError("An integral margin cannot be met")
        amount,node = need,sink
        path = []
        while node != source:
            i,pos = parent[node]
            edge = graph[i][pos]
            path.append(edge)
            amount = min(amount,edge[1])
            node = i
            assert len(path) <= count
        for edge in path:
            edge[1] -= amount
            graph[edge[0]][edge[3]][1] += amount
        need -= amount
        result += amount*dist[sink]
    return result


def supported(h,t,d,part,pair=True):
    """Write the literal coefficient rows before any forced elimination.

    The inner fraction is part/2. Outer masses are 1/d. The common scale
    makes every row and column margin integral. Values are ceiling log2
    of the absolute coefficient, an upper test for the coefficient term.
    """
    q,s = 2**h,2**t
    den = 2*d*(d-1)
    w = den//d
    weights = [w,den//(d-1)] if pair else [w]
    parts = [part,2-part] if pair else [part]
    count = len(weights)
    gains = [den]*(3*count+2)+([den-w,den-w,2*w,0] if pair else [den,den,0,0])
    x,y = 3*count,3*count+1
    xp,yp = {x:-1,x+4:1},{y:-1,y+4:1}
    rows = [({x:1,x+2:1},den),({y:1,y+2:1},den)]
    upper = 0
    for j,(outer,r) in enumerate(zip(weights,parts)):
        a,b,c = 3*j,3*j+1,3*j+2
        for root,idx in [(x,a),(y,b)]:
            rows.append(({idx:1},den-outer))
            rows.append(({root:1,**{idx-3*k:-1 for k in range(j+1)}},outer))
        inner = outer*r//2
        which = a if not j else b
        rows.extend([({c:1},den-inner),({which:q,c:-1},inner)])
        xp[a],yp[b] = 1,1
        if pair:
            xp[which] = xp.get(which,0)-q
            yp[which] = yp.get(which,0)-q*s
            yp[c] = -(q-s)
            upper += outer*(h+t)+inner*h
        else:
            xp[a] -= q
            yp[b] -= q
            yp[c] = -s
            upper += 2*outer*h+inner*t
    rows += [(xp,den),(yp,den)]
    values = [{col:(abs(x)-1).bit_length() for col,x in row.items() if x}
              for row,_ in rows]
    actual = best_flow(gains,[r for _,r in rows],values)
    assert actual <= upper
    return (den,actual,upper)


def table_rows():
    for h in range(2,6):
        for t in range(h):
            for d in range(3,6):
                for part in range(3):
                    for pair in (True,False):
                        yield ("price",int(pair),h,t,d,part,*supported(h,t,d,part,pair))


def sign_rows():
    """Exact Rademacher sums on a grid of group inputs, without simulation."""
    for n in range(1,8):
        for ones in range(n+1):
            for twos in range(n+1-ones):
                z = [1]*ones+[2]*twos+[0]*(n-ones-twos)
                ys = [sum(a*b for a,b in zip(z,s)) for s in product([-1,1],repeat=n)]
                first,second,fourth = (sum(abs(y)**j for y in ys) for j in (1,2,4))
                assert first**2*3*n >= (len(ys)*sum(z))**2
                assert second**3 <= first**2*fourth
                assert fourth*len(ys) <= 3*second**2
                yield ("signs",n,ones,twos,first,second,fourth)


def graph_disagreement(s, projected, k):
    """Read four masses. A shared random sign changes no agreement event."""
    joint = (k*s-projected)/(16*k)
    left, right = s/8, Fraction(1,2)
    table = (joint, left-joint, right-joint, 1-left-right+joint)
    assert min(table) >= 0 and sum(table) == 1
    return table[1]+table[2]


def probe(h, delay, k, part):
    """Images of both marks in the fourth axis with two quarter-mass cells."""
    if not (0 <= delay < h and k > 0 and 0 <= part <= 4):
        raise ValueError("Distinct delays and positive depth required")
    cells = [(delay, 4-part), (h, part)]
    old = sum(Fraction(weight,16)*image(2,h,h+t,2**t,k)
              for t,weight in cells)
    x = k-Fraction(digits(2,h+delay,k)+digits(2,2*h,k),4)
    y = x+old
    assert 0 <= x <= y <= k
    # The projected marks are nested. In the separate-access design,
    # a hidden fair choice inverts the second sign on the X branch.
    nested = (y-x)/k
    graph = (1-graph_disagreement(Fraction(2),x,k)
             + graph_disagreement(Fraction(11,4),y,k))/2
    return nested,graph


def probe_rows():
    """Infer the transformation from the two laws and check mixed inputs."""
    for h in range(1,9):
        for t in range(h):
            best = [probe(h,t,h,j) for j in range(5)]
            for k in range(1,2*h+1):
                now = [probe(h,t,k,j) for j in range(5)]
                record = [h,t,k]
                for i in range(2):
                    keep = (now[0][i]-now[4][i])/(best[0][i]-best[4][i])
                    yes = now[4][i]-keep*best[4][i]
                    assert 0 <= keep <= 1 and 0 <= yes <= 1-keep
                    for at_k,at_h in zip(now,best):
                        assert at_k[i] == keep*at_h[i]+yes
                    for n in (now[0][i],now[4][i],keep,yes):
                        record.extend(n.as_integer_ratio())
                yield ("probe",*record)


def determinant(matrix):
    """An independent determinant from rational elimination with row swaps."""
    n = len(matrix)
    a = [[Fraction(x) for x in row] for row in matrix]
    value = Fraction(1)
    for i in range(n):
        pivot = next((j for j in range(i,n) if a[j][i]),None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i],a[pivot] = a[pivot],a[i]
            value = -value
        f = a[i][i]
        value *= f
        for j in range(i+1,n):
            ratio = a[j][i]/f
            a[j] = [y-ratio*x for x,y in zip(a[i],a[j])]
    assert value.denominator == 1
    return value.numerator


def height_rows():
    """Heights are selected by ascending bits starting at t+1."""
    for t in range(8):
        for mask in range(1,2**(8-t)):
            hs = [h for h in range(t+1,9) if mask & (1 << (h-t-1))]
            matrix = [[image(2,h,h+t,2**t,k)-image(2,h,2*h,2**h,k)
                       for h in hs] for k in hs]
            det = determinant(matrix)
            assert det > 0
            yield ("heights",t,mask,det)


def cross(a,b):
    x,y,z = a
    u,v,w = b
    return (y*w-z*v,z*u-x*w,x*v-y*u)


def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]


def exposed(points):
    """Vertices of a full dimensional 3D hull, by exact supporting planes.

    A point (x,y,z,d) stands for (x/d,y/d,z/d) with positive d.
    Full rank of the normals of its incident supporting planes singles it out.
    """
    vertices = set()
    for origin in points:
        x,y,z,d = origin
        vectors = [(d*i-x*k,d*j-y*k,d*l-z*k)
                   for i,j,l,k in points if (i,j,l,k)!=origin]
        first = perpendicular = None
        for u,v in combinations(vectors,2):
            normal = cross(u,v)
            if not any(normal):
                continue
            signs = [dot(normal,w) for w in vectors]
            if min(signs)<0<max(signs):
                continue
            if first is None:
                first = normal
            elif perpendicular is None:
                p = cross(first,normal)
                if any(p):
                    perpendicular = p
            elif dot(perpendicular,normal):
                vertices.add(origin)
                break
    return vertices


@lru_cache(maxsize=None)
def cumulative(h,t,k):
    return sum(1 for j in range(1,k+1) if j in range(t+1,t+h+1))


def depth_settings(h,H,t,a,graph):
    """Compute the finite hull of laws at the knots, allowing bit reversal.

    The two masses are a/72 and 9/72. Scale the intercept by a common
    integer and divide the two slopes by c times the respective masses.
    """
    scale,base = (1152,576) if graph else (72,0)
    points = {(0,0,0,1),(scale,0,0,1)}
    candidates = []
    for k in sorted({h,h+t,2*h,H,H+t}):
        late = cumulative(h,h,k)
        second = cumulative(H,H,k)
        x = base*k+a*late+9*second
        u = cumulative(h,t,k)-late
        v = cumulative(H,t,k)-second
        candidates.append((k,(x,u,v,k)))
        points.update(((x,u,v,k),(scale*k-x,-u,-v,k)))
    vertices = exposed(points)
    return tuple(k for k,point in candidates if point in vertices)


def setting_rows():
    for h in (3,6,12,18,36,40):
        H = 2*h+8
        for t in range(3):
            for a in range(1,25):
                for graph in (0,1):
                    ks = depth_settings(h,H,t,a,graph)
                    yield ("depths",h,H,t,a,graph,len(ks),*ks)


def controls():
    return [",".join(map(str,row)) for fn in (block_rows,chain_rows,table_rows,sign_rows,
                                              probe_rows,height_rows,setting_rows)
            for row in fn()]


if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 5116
    assert len(set(rows)) == len(rows)
    print("5,116 rank, price, sign and depth comparison checks.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"survival-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("Python and Rust agree on all 5,116 labelled records.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
