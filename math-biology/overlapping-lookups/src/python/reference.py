"""Exact finite witnesses and open-word recovery. Python 3.10+, standard library only."""
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import log2
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
BASES = "TCAG"
SENSE = "ACDEFGHIKLMNPQRSTVWY"
RAW = "7bb666c43bf5968a38995ee3120c0b03177a0ca758bd76c4963b3aa80d7386e1"
FOUR = (
    "FILMV CDEPTW AHKNQY GRS", "FILMV CDEPT AHKNQWY GRS",
    "FILMV DEPTWY ACHKNQ GRS", "FILMV DEPTY ACHKNQW GRS")
FIVE = {12:"FILMV APT CKNW GRS DEHQY", 16:"DEF PRS IKMNV ACGTW HLQY",
        22:"FHLQ PRS IKMN ACGTW DEVY", 23:"FNV PRS HKLQY ACGTW DEIM",
        26:"FILMV APT HKNQY GRS CDEW", 32:"FHLQY PRS IKMNV ACGT DEW"}
SHORT = {2:"AGST DE HKNQY FIL CPRW MV", 3:"FLVW ACDHPY KQRS EGT IMN"}


def require(ok, *message):
    if not ok:
        raise ValueError(*message)


def tables():
    data = (HERE/"tables.tsv").read_bytes()
    require(sha256(data).hexdigest() == RAW, "row digest")
    return {int(j): q for j, q in (line.split() for line in data.decode().splitlines()[1:])}


def words(n):
    return map("".join, product(BASES, repeat=n))


@lru_cache(None)
def book(row):
    return dict(zip(words(3), row, strict=True))


def report(row, x):
    q = book(row)
    return "".join(q[x[j:j+3]] for j in range(len(x)-2))


def project(row, groups):
    blocks = groups.split()
    require("".join(sorted("".join(blocks))) == SENSE, "partition")
    return "".join({x:str(i) for i,g in enumerate(blocks) for x in g}.get(s,"*") for s in row)


def partition(row, m):
    fibres = defaultdict(list)
    for x in words(m+2):
        fibres[report(row,x)].append(x)
    return dict(fibres)


def positions(row, m):
    data = partition(row,m).values()
    return {j+1 for j in range(m+2) if all(len({x[j] for x in xs}) == 1 for xs in data)}


@lru_cache(None)
def local(row):
    pairs = partition(row,2)
    parts = {y:({x[0] for x in xs},{x[1] for x in xs},{x[2:] for x in xs})
             for y,xs in pairs.items()}
    second = all(len(b)==1 for a,b,c in parts.values())
    rect = second and all(len(a)*len(c)==len(pairs[y]) for y,(a,b,c) in parts.items())
    return pairs, parts, second, rect


@lru_cache(None)
def triples(row):
    return frozenset(report(row,x) for x in words(5))


def recover(y, row=None):
    """All words for a rectangular row, without access to the hidden word."""
    if row is None:
        row = tables()[1]
    require(y and set(y) <= set(SENSE+"*"), "enter a nonempty string of printed labels")
    pairs, parts, _, rect = local(row)
    require(rect, "this row needs a different decoder")
    if len(y)==1:
        return sorted(x for x,u in book(row).items() if u==y)
    if len(y)==2:
        return sorted(pairs.get(y,[]))
    for i in range(len(y)-2):
        if y[i:i+3] not in triples(row):
            return []
    middle = "".join(next(iter(parts[y[i:i+2]][1])) for i in range(len(y)-1))
    found = sorted(a+middle+r for a in parts[y[:2]][0] for r in parts[y[-2:]][2])
    require(all(report(row,x)==y for x in found), "re-encoding")
    return found


def cyclic(row, p):
    for x in words(p):
        yield x,report(row,x+(x*2)[:2])


def profile(counts):
    return Counter(counts.values())


def bounds(row):
    left = Counter((x[1:],report(row,x)) for x in words(3))
    right = Counter((x[:2],report(row,x)) for x in words(4))
    return profile(left),profile(right)


def best(row):
    """All widths. An arrow appends two bases giving equal replies."""
    same = defaultdict(list)
    for x,u in book(row).items():
        same[u].append(x)
    arcs = [((x[:2],z[:2]),(x[1:],z[1:])) for xs in same.values() for x in xs for z in xs]

    def chain(arrows):
        layer = [set(product(words(2),repeat=2))]
        while True:
            nxt = {v for u,v in arrows if u in layer[-1]}
            if nxt==layer[-1]:
                return layer
            require(nxt < layer[-1], "layers")
            layer.append(nxt)
    left,right = chain(arcs),chain([(v,u) for u,v in arcs])
    return min(((i+j,i+r+1) for i,a in enumerate(left) for j,b in enumerate(right)
                for r in (0,1) if i+j and all(x[r]==z[r] for x,z in a & b)), default=None)


def search(row, periods=(3,4), separate=True):
    """Anchor by TTT CCC AAA GGG. Prune only collisions with all labels assigned."""
    fixed = {a:i for i,a in enumerate(row[::21])}
    require(len(fixed)==4 and "*" not in fixed, "anchors")
    if separate:
        fixed["*"]=4
    order = [a for a in "ERAQSVLC*WTHDIYNMK" if a in row and a not in fixed]
    require(set(order)==set(row)-fixed.keys(), "order")
    depth = {a:i+1 for i,a in enumerate(order)}
    pending = [[] for _ in range(len(order)+1)]
    for p in periods:
        for _,y in cyclic(row,p):
            pending[max(depth.get(a,0) for a in y)].append(y)
    survivors,active,counts = [],set(),[0]*len(pending)

    def visit(i):
        keys = [tuple(fixed[a] for a in y) for y in pending[i]]
        if len(set(keys))!=len(keys) or active.intersection(keys):
            return
        counts[i]+=1
        active.update(keys)
        if i==len(order):
            survivors.append(" ".join("".join(s for s in SENSE if fixed[s]==k) for k in range(4)))
        else:
            a = order[i]
            for label in range(4):
                fixed[a]=label
                visit(i+1)
            del fixed[a]
        active.difference_update(keys)
    visit(0)
    return sorted(survivors),counts


def refine(groups):
    f,p,k,g = groups.split()
    cut = "DEY" if "Y" in p else "DE"
    blocks = [cut,"".join(s for s in p if s not in cut),"A",k.replace("A","")]
    return " ".join([*blocks,f,g])," ".join([*blocks,"ILM","FV","G","RS"])


def conflicts(row):
    records = {y:xs[0][1] for y,xs in partition(row,2).items()}
    require(positions(row,2)=={2}, "positions")
    out={}
    for u,v in combinations(sorted(records),2):
        if records[u]==records[v]:
            continue
        diffs={"".join(sorted((x,y))) for x,y in zip(u,v) if x!=y}
        if len(diffs)==1:
            out.setdefault(diffs.pop(),(u,v))
    return {a+b:out[a+b] for a,b in combinations("AEKLPV",2)}


def boundary_experiments(row):
    require(bounds(row)==({1:56,2:4},{1:9,2:49,3:7,4:32}),"boundary profiles")
    require(not positions(row,1) and positions(row,2)=={2}, "one or two")
    require(len(conflicts(row))==15,"clique")
    for w in range(2,8):
        actual=Counter(report(row,x) for x in words(w+2))
        got=profile(actual)
        want=({2:[7,42,5,34,1,1],3:[32,174,24,124,2,8],4:[124,694,100,498,6,32]}.get(w)
              or [i*4**(w-5) for i in (504,2780,392,1988,28,128)])
        require(got==dict(zip([1,2,3,4,6,8],want)),w,"spectrum",got)
        require(sum(t*k*{1:0,2:1,3:0,4:2,6:1,8:3}[k] for k,t in got.items())==386*4**(w-2)
                and 3*got[3]+6*got[6]==21*4**(w-2),w,"entropy coefficients")
        if w<=5:
            require(all(len(recover(y,row))==n for y,n in actual.items()),w,"decoder")
    for a,b,x,y,p in [("GCGGT","CAGGT","ARG","QRG",2), ("CCGAA","GAGAA","PRE","ERE",2),
                      ("TCAGA","AGCGT","SQR","SAR",3), ("CGAGA","TCCGT","RER","SPR",3),
                      ("GCGT","AAGA","AR","KR",2), ("GAGA","CCGT","ER","PR",2),
                      ("TCTT","AGTT","SL","SV",2), ("TCGT","GGGT","SR","GG",2)]:
        require(report(row,a)==x and report(row,b)==y and a[p-1]!=b[p-1],"split conflict",a,b)
    for m,g in SHORT.items():
        require(m in positions(project(row,g),m),"redesign")
    for p in FOUR:
        f = project(row,p)
        require(positions(f,4)=={4} and not positions(f,3) and len(partition(f,4))==323,p)
        g,h = refine(p)
        require(3 in positions(project(row,g),3) and 2 in positions(project(row,h),2),"nested")
    require(len(search(row,(4,))[0])==6 and not search(row,(4,),False)[0],"star control")
    changed=row[:4]+row[16:20]+row[8:16]+row[4:8]+row[20:]
    require(Counter(changed)==Counter(row) and changed[::21]==row[::21] and
            [i for i,a in enumerate(changed) if a=="*"]==[10,11,14] and positions(changed,2)=={2}
            and [len({y[:k] for _,y in cyclic(changed,3)}) for k in (1,2,3)]==[21,61,64]
            and not search(changed)[0], "swapped boxes")
    chain="TTAACTGA"
    phases=[chain[j:]+chain[:j] for j in range(8)]
    require(len({x[:2] for x in phases})==8, "second-order")
    require(profile(Counter(report(row,x[:4]) for x in phases))=={1:6,2:1} and
            len({report(row,x[:5]) for x in phases})==8,"phase example")
    require(len({tuple(sorted(y)) for _,y in cyclic(row,3)})==24,"unordered turn")
    sense=Counter(row.replace("*",""))
    require(abs(log2(61)-sum(n*log2(n) for n in sense.values())/61-4.139193)<0.0000005,
            "sense entropy")


def census():
    lines=["id,pairs,second,rect,raw_width,cycle2,cycle3,valid4,min_groups"]
    certificates=["id,partition,width,position"]
    for j,q in tables().items():
        pairs,_,second,rect=local(q)
        raw=best(q)
        require(raw[0]==(3 if j in (16,22,26) else 2),j,"width")
        survivors,counts=search(q)
        if j==1:
            require(set(survivors)==set(FOUR) and sum(counts)==608,"four groups")
        valid=[]
        for groups in survivors:
            inv=best(project(q,groups))
            certificates.append(f"{j},{groups},{inv[0]},{inv[1]}" if inv else f"{j},{groups},-,-")
            if inv:
                valid.append(groups)
        require(bool(valid)==(j not in FIVE),j,"minimum")
        if not valid:
            require(best(project(q,FIVE[j])),j,"five groups")
        cyc=[len({y[:i] for _,y in cyclic(q,3)}) for i in (2,3)]
        require(cyc[-1]==64,j,"turn")
        lines.append(",".join(map(str,[j,len(pairs),int(second),int(rect),raw[0],*cyc,len(valid),
                                      4 if valid else 5])))
    return "\n".join(lines)+"\n","\n".join(certificates)+"\n"


if __name__=="__main__":
    if len(sys.argv)==3 and sys.argv[1]=="--record":
        words_found=recover(sys.argv[2])
        print(" ".join(words_found) or "Impossible report")
    elif len(sys.argv)==2 and sys.argv[1] in ("--csv","--certificates"):
        print(census()[int(sys.argv[1]=="--certificates")],end="")
    else:
        require(len(sys.argv)==1, "use --record SA, --csv, --certificates or no option")
        for file,data in zip(["catalogue.csv","partitions.csv"],census(),strict=True):
            require(data.encode()==(HERE/file).read_bytes(), file)
        boundary_experiments(tables()[1])
        print("PASS standard boundary counts through width 7, inverses, conflicts, all 27 rows.")

