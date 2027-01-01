//! Native finite checks of paired returns, no dependencies.
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{BufWriter, Write};
type Id = usize;
type Pair = [Id; 2];
type Jet = [[i128; 4]; 2];
type Poly = Vec<[i128; 4]>;
type Out = BufWriter<File>;
fn csv(name: &str, header: &str) -> Out {
    let mut f = BufWriter::new(File::create_new(name).unwrap());
    writeln!(f, "{header}").unwrap();
    f
}
fn unit(i: usize) -> Jet {
    let mut j = [[0; 4]; 2];
    j[i / 2][0] = 1;
    j
}
// The construction uses the recurrence Z=(X+Y)/(1+t), not depth histograms.
#[derive(Default)]
struct Graph {
    edges: Vec<Pair>,
    jet: Vec<Jet>,
    names: BTreeMap<Pair, Id>,
}
impl Graph {
    fn new() -> Self {
        Self {
            edges: vec![[0, 0]; 4],
            jet: (0..4).map(unit).collect(),
            names: BTreeMap::new(),
        }
    }
    fn add(&mut self, x: Id, y: Id) -> Id {
        if let Some(&id) = self.names.get(&[x, y]) {
            return id;
        }
        let id = self.edges.len();
        let mut j = [[0; 4]; 2];
        for (i, row) in j.iter_mut().enumerate() {
            for r in 0..4 {
                row[r] =
                    self.jet[x][i][r] + self.jet[y][i][r] - if r == 0 { 0 } else { row[r - 1] };
            }
        }
        self.jet.push(j);
        self.edges.push([x, y]);
        self.names.insert([x, y], id);
        id
    }
    fn join(&mut self, xs: &[Id]) -> Id {
        assert!(!xs.is_empty());
        if xs.len() == 1 {
            return xs[0];
        }
        let (l, r) = xs.split_at(xs.len() / 2);
        let a = self.join(l);
        let b = self.join(r);
        self.add(a, b)
    }
    fn copies(&mut self, x: Id, n: usize) -> Id {
        assert!(n > 0);
        if n == 1 {
            return x;
        }
        let a = self.copies(x, n / 2);
        let b = if n.is_multiple_of(2) {
            a
        } else {
            self.copies(x, n / 2 + 1)
        };
        self.add(a, b)
    }
    // Reserve a left prefix for marked leaves. Reuse all constant subtrees.
    fn reserve(&mut self, p: Id, n: usize, stars: usize) -> Id {
        assert!(n >= stars && n > 0);
        if stars == 0 {
            return self.copies(p, n);
        }
        if stars == n {
            return self.copies(p + 1, n);
        }
        let a = self.reserve(p, n / 2, stars.min(n / 2));
        let b = self.reserve(p, n - n / 2, stars.saturating_sub(n / 2));
        self.add(a, b)
    }
    fn block(&mut self, x: Id, c: Cfg) -> Id {
        let (mut a, mut b) = (x, x);
        for _ in 0..c.w {
            let z = self.add(if c.fib { a } else { b }, b);
            a = b;
            b = z;
        }
        for i in 0..2 {
            assert_eq!(self.jet[b][i][0], self.jet[x][i][0] * (c.base as i128));
        }
        b
    }
    fn replace_first(&mut self, arm: Id, slot: Id, other: Id) -> Id {
        if arm == slot {
            return other;
        }
        assert!(arm >= 4);
        let [a, b] = self.edges[arm];
        let a2 = self.replace_first(a, slot, other);
        self.add(a2, b)
    }
    fn switch(&mut self, p: Id, order: usize, on: bool) -> Id {
        let ab = self.add(p, p);
        let abc = self.add(p, ab);
        let comb = self.add(p, abc);
        let balanced = self.add(ab, ab);
        let signs = match order {
            1 => [1, 0, 0, 0],
            2 => [1, -1, 0, 0],
            3 => [1, -1, -1, 1],
            _ => unreachable!(),
        };
        let mut x = [p; 7];
        for i in 0..4 {
            x[i] = if (on && signs[i] == 1) || (!on && signs[i] == -1) {
                comb
            } else {
                balanced
            };
        }
        // 00, 010, 011, 1000, 1001, 101, 11.
        let l1 = self.add(x[1], x[2]);
        let l = self.add(x[0], l1);
        let r2 = self.add(x[3], x[4]);
        let r1 = self.add(r2, x[5]);
        let r = self.add(r1, x[6]);
        self.add(l, r)
    }
    fn switch_frame(&mut self, p: Id, order: usize, d: usize, base: usize) -> Id {
        let a = self.switch(p, order, false);
        let b = self.switch(p, order, true);
        let mut sides = vec![a; base - 1];
        sides[..d].fill(b);
        self.join(&sides)
    }
    fn third(&mut self, c: Cfg) -> Option<Id> {
        if c.h == 1 {
            return None;
        }
        let mut digits = digits(c.h - 1, c.base);
        let mut x = self.copies(2, digits.pop().unwrap());
        for &n in digits.iter().rev() {
            x = self.block(x, c);
            if n != 0 {
                let y = self.copies(2, n);
                x = self.add(x, y);
            }
        }
        assert_eq!(self.jet[x][1][0], (c.h - 1) as i128);
        Some(x)
    }
}
fn digits(mut x: usize, b: usize) -> Vec<usize> {
    let mut d = vec![];
    while x > 0 {
        d.push(x % b);
        x /= b;
    }
    d
}
#[derive(Clone, Copy)]
struct Cfg {
    fib: bool,
    w: usize,
    base: usize,
    k: usize,
    s: usize,
    h: usize,
    axes: bool,
}
impl Cfg {
    fn matrix(self) -> [[usize; 2]; 2] {
        let q = 1000 * self.base;
        [[q, q + 1], [q - 1, q]]
    }
    fn target(self, r: usize, i: usize, j: usize) -> i128 {
        // Equal elementary lengths 1 in the local prescription. The V directions are E11,E12,E21.
        if self.axes {
            if self.s < (1 << r) {
                return 0;
            }
            let sign = match (r, i, j) {
                (1, 1, 1) => 1,
                (2, 0, 1) | (3, 1, 0) => -1,
                _ => 0,
            };
            return sign * ((self.s >> r) as i128);
        }
        let raw = 47 * self.h
            + 23 * self.k
            + 11 * self.w
            + 7 * r
            + 13 * i
            + 17 * j
            + 19 * i * j
            + 31 * i * r
            + 5 * j * r;
        (raw % self.s) as i128
    }
    fn template_target(self, r: usize, i: usize, j: usize) -> i128 {
        let u = self.matrix();
        (self.target(r, i, 0) * u[0][j] as i128 + self.target(r, i, 1) * u[1][j] as i128)
            .rem_euclid(self.s as i128)
    }
}
struct Plan {
    col: usize,
    p: [usize; 2],
    cap: Vec<usize>,
    high: Vec<usize>,
    l: usize,
    exp: usize,
    digits: Vec<Vec<usize>>,
    adjust: Vec<[[usize; 3]; 2]>,
}
impl Plan {
    fn new(c: Cfg, col: usize) -> Self {
        let u = c.matrix();
        let b = c.base;
        let mut p = [0; 2];
        let mut cap = vec![];
        for i in 0..2 {
            p[i] = if c.k > 1 {
                u[i][col].div_ceil(2)
            } else {
                u[i][col]
            };
            cap.push(c.s * u[i][col] - p[i] - if i == col { 2 * b } else { 0 });
        }
        if c.h > 1 {
            cap.push(c.s * u[1][col]);
        }
        let (mut exp, mut l) = (1, 0);
        while exp < c.s {
            exp *= b;
            l += 1;
        }
        assert!(exp >= c.s && exp < c.s * b);
        let mut high = vec![];
        let mut per = vec![vec![]; l];
        for (i, &n) in cap.iter().enumerate() {
            assert!((400 * b * c.s..=1001 * b * c.s).contains(&n));
            let cost = if i < 2 { 57 * (b - 1) + 1 } else { 1 };
            let mut pow = 1;
            let mut mandatory = 0;
            for _ in 0..l {
                mandatory += cost * pow;
                pow *= b;
            }
            assert_eq!(mandatory, cost * (exp - 1) / (b - 1));
            assert!(mandatory <= 58 * exp);
            let mut rest = n - mandatory;
            for slot in &mut per {
                slot.push(rest % b);
                rest /= b;
            }
            assert!((1..=1001 * b).contains(&rest));
            let mut check = rest;
            for slot in per.iter().rev() {
                check = b * check + cost + slot[i];
            }
            assert_eq!(check, n);
            high.push(rest);
        }
        Self {
            col,
            p,
            cap,
            high,
            l,
            exp,
            digits: per,
            adjust: vec![[[0; 3]; 2]; l],
        }
    }
    fn body(&self, g: &mut Graph, c: Cfg, third: Option<Id>) -> Id {
        let mut x = vec![0, 2];
        if let Some(a) = third {
            x.push(a);
        }
        let top: Vec<_> = self
            .high
            .iter()
            .enumerate()
            .map(|(i, &n)| g.copies(x[i], n))
            .collect();
        let mut t = g.join(&top);
        for stage in (0..self.l).rev() {
            let mut ys = vec![g.block(t, c)];
            for (i, &node) in x.iter().enumerate().take(2) {
                for r in 1..=3 {
                    ys.push(g.switch_frame(node, r, self.adjust[stage][i][r - 1], c.base));
                }
            }
            for (i, &node) in x.iter().enumerate() {
                ys.push(g.copies(node, 1 + self.digits[stage][i]));
            }
            t = g.join(&ys);
        }
        assert_eq!(g.jet[t][0][0], self.cap[0] as i128);
        assert_eq!(
            g.jet[t][1][0],
            (self.cap[1] + self.cap.get(2).copied().unwrap_or(0) * (c.h - 1)) as i128
        );
        t
    }
    fn head(&self, g: &mut Graph, arms: Pair, mark: [usize; 2], body: Id) -> Id {
        let r0 = g.reserve(0, self.p[0], mark[0]);
        let r1 = g.reserve(2, self.p[1], mark[1]);
        g.join(&[arms[0], arms[1], r0, r1, body])
    }
    fn plain(&self, g: &mut Graph, c: Cfg, body: Id, mark: [usize; 2]) -> Id {
        let x = 2 * self.col;
        let a = g.block(x, c);
        let b = g.copies(x, c.base);
        self.head(g, [a, b], mark, body)
    }

    fn tune(&mut self, g: &mut Graph, c: Cfg, third: Option<Id>) -> (Id, Id) {
        let mut body = self.body(g, c, third);
        let mut plain = self.plain(g, c, body, [0, 0]);
        for r in 1..=3 {
            let prev = g.jet[plain];
            let mut changes = [0; 2];
            for i in 0..2 {
                let diag = (i == self.col && r == 1) as i128;
                let mut digit = (prev[i][r] - diag - c.template_target(r, i, self.col))
                    .rem_euclid(c.s as i128) as usize;
                assert!(digit < self.exp);
                changes[i] = digit;
                for stage in 0..self.l {
                    self.adjust[stage][i][r - 1] = digit % c.base;
                    digit /= c.base;
                }
                assert_eq!(digit, 0);
            }
            body = self.body(g, c, third);
            plain = self.plain(g, c, body, [0, 0]);
            for i in 0..2 {
                assert_eq!(g.jet[plain][i][..r], prev[i][..r]);
                assert_eq!(g.jet[plain][i][r], prev[i][r] - changes[i] as i128);
            }
        }
        (body, plain)
    }
    // mark = 0 for none, 1 for root, 2 for its one marked immediate child.
    fn outer(&self, g: &mut Graph, c: Cfg, body: Id, plain: Id, v: usize, mark: u8) -> Id {
        assert!(v > 0);
        let x = 2 * self.col;
        let d = (v - 1) % c.base;
        let next = (v - 1) / c.base;
        let mut slots = vec![x; c.base];
        for (i, slot) in slots.iter_mut().enumerate().take(d) {
            let child = if mark == 1 && i == 0 {
                self.outer(g, c, body, plain, 1, 2)
            } else {
                plain
            };
            *slot = g.add(x, child);
        }
        let side = g.join(&slots);
        let arm = if next == 0 {
            g.block(x, c)
        } else {
            let rec = self.outer(g, c, body, plain, next, 0);
            let slot = g.add(x, rec);
            let initial = g.block(slot, c);
            if mark == 1 && d == 0 {
                let marked = self.outer(g, c, body, plain, next, 2);
                let replacement = g.add(x, marked);
                g.replace_first(initial, slot, replacement)
            } else {
                initial
            }
        };
        let u = c.matrix();
        let primes = match mark {
            1 => self.p,
            2 => [u[0][self.col] - self.p[0], u[1][self.col] - self.p[1]],
            _ => [0, 0],
        };
        let t = self.head(g, [arm, side], primes, body);
        for i in 0..2 {
            assert_eq!(g.jet[t][i][0], v as i128 * g.jet[plain][i][0]);
        }
        t
    }
}
// Depth distributions via incoming path counts. The return labels stop the expansion.
fn histogram(graph: &[Pair], root: Id) -> Poly {
    let mut hist = vec![];
    let mut active = BTreeMap::from([(root, 1i128)]);
    while !active.is_empty() {
        let mut next = BTreeMap::new();
        let mut row = [0; 4];
        for (id, n) in active {
            if id < 4 {
                row[id] += n;
            } else {
                for a in graph[id] {
                    *next.entry(a).or_insert(0i128) += n;
                }
            }
        }
        hist.push(row);
        active = next;
        assert!(hist.len() <= graph.len());
    }
    hist
}
fn binomial_jet(p: &Poly) -> Jet {
    let mut j = [[0; 4]; 2];
    for (l, counts) in p.iter().enumerate() {
        let l = l as i128;
        let mul = [1, -l, l * (l + 1) / 2, -l * (l + 1) * (l + 2) / 6];
        for i in 0..2 {
            for r in 0..4 {
                j[i][r] += mul[r] * (counts[2 * i] + counts[2 * i + 1]);
            }
        }
    }
    j
}
fn mass(p: &Poly) -> [i128; 4] {
    let mut totals = [0; 4];
    for x in p {
        for i in 0..4 {
            totals[i] += x[i];
        }
    }
    totals
}
fn vecsum(a: &[i128], b: &[i128]) -> Vec<i128> {
    let mut c = vec![0; a.len().max(b.len())];
    for (i, &x) in a.iter().enumerate() {
        c[i] += x;
    }
    for (i, &x) in b.iter().enumerate() {
        c[i] += x;
    }
    c
}
fn shift(a: &[i128], n: usize) -> Vec<i128> {
    let mut b = vec![0; n];
    b.extend_from_slice(a);
    b
}
fn product(a: &[i128], b: &[i128]) -> Vec<i128> {
    let mut c = vec![0; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            c[i + j] += x * y;
        }
    }
    c
}
fn trim(mut x: Vec<i128>) -> Vec<i128> {
    while x.last() == Some(&0) {
        x.pop();
    }
    x
}
fn prefix_depth(size: usize, used: usize) -> Vec<i128> {
    if used == 0 {
        return vec![0];
    }
    if size == 1 {
        return vec![1];
    }
    let n = size / 2;
    shift(
        &vecsum(
            &prefix_depth(n, n.min(used)),
            &prefix_depth(size - n, used.saturating_sub(n)),
        ),
        1,
    )
}
fn first_depth(c: Cfg) -> Vec<i128> {
    if !c.fib {
        return shift(&[1i128 << c.w], c.w);
    }
    let (mut a, mut b) = (vec![1], vec![1]);
    for _ in 0..c.w {
        let z = shift(&vecsum(&a, &b), 1);
        a = b;
        b = z;
    }
    b
}
// Iterative product-sum across the selected digit blocks.
// The arms are both at depth two in the five-input joining frame.
fn common(c: Cfg) -> (Vec<i128>, usize) {
    let f = first_depth(c);
    assert_eq!(f.iter().sum::<i128>(), c.base as i128);
    let step = shift(&f, 3);
    let mut factor = vec![0];
    let mut weight = vec![1];
    let mut v = c.k;
    let mut stages = 0;
    let mut reconstructed = 0;
    let mut power = 1;
    while v > 0 {
        let d = (v - 1) % c.base;
        v = (v - 1) / c.base;
        let term = vecsum(&[1], &shift(&prefix_depth(c.base, d), 3));
        factor = vecsum(&factor, &product(&weight, &term));
        weight = product(&weight, &step);
        reconstructed += power * (1 + d);
        power *= c.base;
        stages += 1;
    }
    assert_eq!(reconstructed, c.k);
    assert_eq!(factor.iter().sum::<i128>(), c.k as i128);
    (trim(factor), stages)
}
fn relation(p: &Poly, i: usize, j: usize) -> Vec<i128> {
    let mut v = vec![0; p.len() + 1];
    for (d, x) in p.iter().enumerate() {
        v[d + 1] += x[2 * i] + x[2 * i + 1];
    }
    if i == j {
        v[0] -= 1;
        v[1] += 1;
    }
    trim(v)
}
fn switches(out: &mut Out) {
    let mut g = Graph::new();
    let mut expected = vec![0, 0, 0, 1, -3, 2];
    for r in 1..=3 {
        let a = g.switch(0, r, false);
        let b = g.switch(0, r, true);
        let pa = histogram(&g.edges, a);
        let pb = histogram(&g.edges, b);
        assert_eq!(mass(&pa), [19, 0, 0, 0]);
        assert_eq!(mass(&pb), mass(&pa));
        let mut change = vec![0; pa.len().max(pb.len())];
        for (i, x) in pa.iter().enumerate() {
            change[i] -= x[0];
        }
        for (i, x) in pb.iter().enumerate() {
            change[i] += x[0];
        }
        assert_eq!(trim(change.clone()), expected);
        let ja = binomial_jet(&pa);
        let jb = binomial_jet(&pb);
        for i in 0..=r {
            assert_eq!(jb[0][i] - ja[0][i], -((i == r) as i128));
        }
        for (d, &x) in change.iter().enumerate() {
            let l = pa.get(d).map_or(0, |z| z[0]);
            let u = pb.get(d).map_or(0, |z| z[0]);
            writeln!(out, "{r},{d},{l},{u},{x}").unwrap();
        }
        expected = product(&expected, &[1, -1]);
    }
}

fn compact(g: &Graph, roots: Pair) -> Vec<Pair> {
    let mut reachable = BTreeSet::new();
    let mut stack = roots.to_vec();
    while let Some(i) = stack.pop() {
        if reachable.insert(i) && i >= 4 {
            stack.extend(g.edges[i]);
        }
    }
    let mut ren = vec![usize::MAX; g.edges.len()];
    for (i, &v) in reachable.iter().enumerate() {
        ren[v] = i;
    }
    let mut edges = vec![];
    for &v in &reachable {
        if v < 4 {
            assert_eq!(ren[v], v);
            edges.push([v, ren[roots[v / 2]]]);
        } else {
            edges.push(g.edges[v].map(|a| ren[a]));
        }
    }
    edges
}
fn connected(e: &[Pair]) {
    let mut rev = vec![vec![]; e.len()];
    for (v, p) in e.iter().enumerate() {
        for &x in p {
            rev[x].push(v);
        }
    }
    for inverse in [false, true] {
        let mut seen = vec![false; e.len()];
        let mut stack = vec![0];
        while let Some(v) = stack.pop() {
            if !seen[v] {
                seen[v] = true;
                if inverse {
                    stack.extend(&rev[v]);
                } else {
                    stack.extend(e[v]);
                }
            }
        }
        assert!(seen.into_iter().all(|b| b));
    }
}
fn split_twins(e: &[Pair]) -> (Vec<Pair>, Vec<Id>) {
    let mut q: Vec<Id> = (0..e.len()).collect();
    let mut twins = vec![None; e.len()];
    for &[x, y] in e {
        if x == y && twins[x].is_none() {
            twins[x] = Some(q.len());
            q.push(x);
        }
    }
    let j: Vec<Pair> = e
        .iter()
        .map(|&[x, y]| [x, if x == y { twins[x].unwrap() } else { y }])
        .collect();
    let out: Vec<Pair> = q.iter().map(|&v| j[v]).collect();
    for i in 0..e.len() {
        assert_eq!(j[i].map(|a| q[a]), e[i]);
    }
    for (i, p) in out.iter().enumerate() {
        assert_ne!(p[0], p[1]);
        assert_eq!(*p, j[q[i]]);
        assert_eq!(p.map(|a| q[a]), e[q[i]]);
    }
    connected(&out);
    (out, q)
}
struct Writers {
    cases: Out,
    coeff: Out,
    graph: Out,
    poly: Out,
}
fn graph_rows(out: &mut Out, id: usize, name: &str, e: &[Pair], q: Option<&[Id]>) {
    for (i, &[l, r]) in e.iter().enumerate() {
        let parent = q.map_or(i, |a| a[i]);
        writeln!(out, "{id},{name},{i},{l},{r},{parent}").unwrap();
    }
}
fn run_case(id: usize, c: Cfg, f: &mut Writers) {
    let keep = c.axes && c.w == 2;
    let (factor, stages) = common(c);
    let u = c.matrix();
    let uinv = [
        [u[1][1] as i128, -(u[0][1] as i128)],
        [-(u[1][0] as i128), u[0][0] as i128],
    ];
    assert_eq!(u[0][0] * u[1][1] - u[0][1] * u[1][0], 1);
    let mut g = Graph::new();
    let third = g.third(c);
    let mut roots = [0; 2];
    let mut shape = [[[0i128; 4]; 2]; 2];
    let mut exact = vec![];
    let mut max_depth = 0;
    let mut inner = 0;
    for j in 0..2 {
        let mut p = Plan::new(c, j);
        inner = p.l;
        let (body, plain) = p.tune(&mut g, c, third);
        let tree = p.outer(&mut g, c, body, plain, c.k, 1);
        roots[j] = tree;
        let t = histogram(&g.edges, plain);
        let actual = histogram(&g.edges, tree);
        assert_eq!(binomial_jet(&t), g.jet[plain]);
        assert_eq!(binomial_jet(&actual), g.jet[tree]);
        max_depth = max_depth.max(actual.len() - 1);
        let mut coeff = binomial_jet(&t);
        coeff[j][1] -= 1;
        shape[j] = coeff;
        let counts = mass(&actual);
        for i in 0..2 {
            let m = c.k * c.s * if i == 1 { c.h } else { 1 };
            assert_eq!(counts[2 * i], ((m - 1) * u[i][j]) as i128);
            assert_eq!(counts[2 * i + 1], u[i][j] as i128);
            let lhs = relation(&actual, i, j);
            let rhs = trim(product(&factor, &relation(&t, i, j)));
            assert_eq!(lhs, rhs);
            if keep {
                let limit = lhs.len().max(t.len() + 1).max(factor.len());
                let orig = relation(&t, i, j);
                for d in 0..limit {
                    let val = |x: &[i128]| x.get(d).copied().unwrap_or(0);
                    writeln!(
                        f.poly,
                        "{id},{i},{j},{d},{},{},{},{}",
                        val(&orig),
                        val(&factor),
                        val(&lhs),
                        val(&rhs)
                    )
                    .unwrap();
                }
            }
        }
        exact.push(actual);
    }
    for i in 0..2 {
        for j in 0..2 {
            let counts = mass(&exact[j]);
            let mut values = [0; 4];
            let mut expected = [0; 4];
            for r in 0..4 {
                values[r] = shape[0][i][r] * uinv[0][j] + shape[1][i][r] * uinv[1][j];
                expected[r] = if r == 0 {
                    if i == j {
                        (c.s * if i == 1 { c.h } else { 1 }) as i128
                    } else {
                        0
                    }
                } else {
                    c.target(r, i, j).rem_euclid(c.s as i128)
                };
                if r == 0 {
                    assert_eq!(values[0], expected[0]);
                } else {
                    assert_eq!(values[r].rem_euclid(c.s as i128), expected[r]);
                }
            }
            writeln!(
                f.coeff,
                "{id},{i},{j},{},{},{},{},{},{},{},{},{},{}",
                counts[2 * i],
                counts[2 * i + 1],
                values[0],
                values[1],
                values[2],
                values[3],
                expected[0],
                expected[1],
                expected[2],
                expected[3]
            )
            .unwrap();
        }
    }
    let original = compact(&g, roots);
    connected(&original);
    for j in 0..2 {
        let root = original[2 * j][1];
        assert_eq!(root, original[2 * j + 1][1]);
        assert_eq!(histogram(&original, root), exact[j]);
    }
    if keep {
        graph_rows(&mut f.graph, id, "original", &original, None);
    }
    let mut size = original.len();
    if c.fib {
        let (e, q) = split_twins(&original);
        size = e.len();
        if keep {
            graph_rows(&mut f.graph, id, "distinct", &e, Some(&q));
        }
    }
    let kind = if c.axes {
        "three_axes"
    } else {
        "free_residues"
    };
    let mode = if c.fib { "fibonacci" } else { "doubling" };
    let m1 = c.k * c.s;
    let m2 = m1 * c.h;
    let thirds = digits(c.h - 1, c.base).len();
    writeln!(f.cases,"{id},{mode},{},{},{kind},{},{},{},{m1},{m2},{stages},{inner},{thirds},{},{max_depth},{},{},{size},{},PASS",
        c.w,c.base,c.k,c.s,c.h,factor.len()-1,original.len(),size-original.len(),keep as u8).unwrap();
}
fn main() -> std::io::Result<()> {
    prescribed_actions_controls::destination()?;
    let mut sw = csv("switches.csv", "order,depth,initial,changed,difference");
    switches(&mut sw);
    let mut f = Writers {
        cases: csv(
            "cases.csv",
            "id,mode,w,base,targets,k,s,h,m1,m2,outer_stages,inner_stages,third_digits,K_degree,max_depth,before_copy,duplicates,final_types,witness_saved,status",
        ),
        coeff: csv(
            "coefficients.csv",
            "id,packet,root,plain,primed,F0,F1,F2,F3,wanted0,wanted1_mod_s,wanted2_mod_s,wanted3_mod_s",
        ),
        graph: csv("tables.csv", "id,version,type,child_1,child_2,merged_type"),
        poly: csv(
            "polynomials.csv",
            "id,packet,root,y_degree,y_template_relation,K,y_full_relation,product",
        ),
    };
    let mut count = 0;
    for fib in [false, true] {
        for w in [2, 3, 5] {
            let (mut a, mut b) = (1usize, 1usize);
            for _ in 0..w {
                (a, b) = (b, if fib { a + b } else { b + b });
            }
            let c = Cfg {
                fib,
                w,
                base: b,
                k: 1,
                s: 1,
                h: 1,
                axes: false,
            };
            let set = BTreeSet::from([1, 2, b - 1, b, b + 1, b * b - 1, b * b, b * b + 1]);
            for &k in &set {
                for &s in &set {
                    if k == 1 && s == 1 {
                        continue;
                    }
                    for h in [1, 2, b + 1, b * b] {
                        count += 1;
                        run_case(count, Cfg { k, s, h, ..c }, &mut f);
                    }
                }
            }
            for (k, s, h) in [
                (2, 1, 1),
                (1, 2, 1),
                (2, 4, 2),
                (2, 8, 4),
                (b + 1, 8, b + 2),
                (b * b + b + 1, 4, b * b + 1),
                (1, 8, b * b + 2),
            ] {
                count += 1;
                run_case(
                    count,
                    Cfg {
                        k,
                        s,
                        h,
                        axes: true,
                        ..c
                    },
                    &mut f,
                );
            }
        }
    }
    sw.flush().unwrap();
    for out in [&mut f.cases, &mut f.coeff, &mut f.graph, &mut f.poly] {
        out.flush().unwrap();
    }
    println!(
        "paired returns control: {count} cases, both block constructions, exact coefficients and graph checks passed."
    );
    Ok(())
}
