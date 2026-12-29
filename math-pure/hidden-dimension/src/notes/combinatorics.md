# Individual readings, tree costs and bands

The short list, the chart and the terminal convention are those in the research article. The following proofs give a sharp bandwidth at **every** cutoff, a smaller dual program, and a finite decision test for each individual corner. All dimensions in the observation problem are ambient dimensions.

## 1. What a unit represents

Keep the short protocol and all its exact complementary targets. The central pairs are complementary in almost every draw since both the meet and the missing dimension of the sum have expectation zero. The finite intersection of the corresponding probability-one events suffices. Three pairwise complementary central subspaces have the same dimension, namely half the ambient dimension. They can be written as two axes and a diagonal. The higher selectors and reflected cuts then give exactly the complementary chart in the article.

Write m for the triangular mixed-increment matrix of the ordered corners, with row totals p, column totals h and diagonal c. The normalization is |m| = sum of all entries = 1/2. In integer units a draw has |m| = d/2. The conditions m ≥ 0 and h ≤ 2p are necessary and sufficient in this chart. The quotient construction in Theorem 5.1 and §7.1 of the article prescribes the diagonal injection on the common part at each step and extends it to the full quotient. The prescribed and free dimensions add correctly, including at repeated cuts. No field-size assumption is needed. Taking the coordinate pair X,D and applying that construction gives integer realization. Finite mixtures of rational vertices handle real entries. This reasoning only concerns the indicated common-selector corners. It does not impose additional cyclic readings.

An integer unit (a,b) with a < b is a node of label a attached to a node of label b. A diagonal unit marks a root and uses one of its own two slots. At label b there are exactly 2p_b−c_b child slots. The strict increase of labels toward the parent precludes any nontrivial cycle. Thus independent injections of child lists into their slots suffice. Splitting a draw into individual components and using their size fractions as probabilities preserves every normalized reading. It weakly reduces **every** upper tail at once, and yields the maximum reciprocal dimension. This is a decomposition of tables. The original flags need not split.

Each nonempty integer table has positive trace. Exactly the trace-one tables are indecomposable. Theorem 8.1 gives the extreme rays. On the slice of trace one, a randomized downward chain can use the ratios of the target cells to the target available capacity, since the capacity is linear in the counts already realized. Its mean table is the target. Zero coordinates and saturated used columns force every pure chain ray. The 2ⁿ−1 rays should be distinguished from the much larger collection of integral trace-one arrays.

## 2. Upper-tail cost and a compact dual

Set S = 2^(n−1) and K = ceil(L/2), so the ambient event d ≥ L means a component has at least K nodes. For any unnormalized nonzero m minimize the sum of tree sizes on components of size at least K, using nonnegative real intensities with total table m. Denote the answer by V_K(m). The probability is V_K(m)/|m|. In particular it is 2V_K(m) for ambient-normalized readings. Every tree law realizes its table, and the splitting argument proves exactness against unrestricted original draws. Every tail minimizer chosen among trees also maximizes the reciprocal mean. This makes no assertion that one law minimizes all cutoffs.

There is no need to enumerate the tree columns to evaluate the dual. Give cell (i,j) a real price y(i,j), and maximize the pairing of y with m. The first set of constraints is that 1−y be nonnegative on the whole cone. By Farkas' lemma this means

    1−y(i,j) = a(i,j) + 2b_i − b_j,    a(i,j) ≥ 0, b_i ≥ 0.

This formula includes i=j. The remaining constraints require total price at most zero on every tree of size less than K. For each nonroot label j, F(j,s) bounds from above the best price of a subtree with s nodes excluding the edge to its parent. H(j,s) bounds the price of one occupied slot of j including the attachment edge, and H(j,0)=0. Use only feasible sizes at most K−1 and impose

    H(j,s) ≥ y(i,j) + F(i,s)             for i<j with feasible size s>0,
    F(j,1+u+v) ≥ H(j,u) + H(j,v)         for two feasible slots,
    y(j,j) + H(j,s) ≤ 0                  for 0≤s≤K−2.

A nonroot label i has possible subtree sizes from 1 through 2^i−1 by pruning a full subtree. A slot of parent j has possible sizes from 0 through 2^(j−1)−1. Induction in the label gives the exact maxima when these bounds are chosen minimally. The root has only one child slot. This proves equivalence with the full dual using O(n²K+nK²) inequalities. For observations on a subset of the table, constrain y to lie in the span of the measured functionals when optimizing over all completions. This follows directly by dualizing the corresponding tree program. The bound is polynomial in K and n, which does not give polynomial dependence on the bit length of K.

For the extreme cutoff K=S, write e_{j−1}=m(j−1,j) and b_j=2p_j−c_j−e_{j−1}. In integer units each b_j counts all vacancies and all children jumping over j−1. A maximum tree must start at n and have none of those defects above level one. At each level j descending from n to 2, assign the b_j defects to distinct still intact n-root trees first, selecting one available slot from each. As long as a tree is intact all its relevant slots at that level exist. The remaining prescribed defects can go anywhere among the remaining slots. Attached children of a given label are interchangeable because their own assignments are made later. This procedure realizes every cell and leaves exactly (c_n−sum b_j)₊ full components. The lower bound on an arbitrary forest holds because each broken n-root requires at least one defect. The optimum is therefore S(c_n−sum b_j)₊/|m|. For real m one may cut the normalized polytope by the sign of this linear expression and mix rational vertices on the same side.

## 3. All cutoffs and the sharp bandwidth

The short list is free throughout this section. A band of width w adds all raw corners T(i,j) with 0≤i<j<n and j−i≤w. The bookkeeping column j=n consists of singles. With width one as the convention for no extra readings, the least sufficient band for the value on every feasible full table is

    1                                      if K≤1 or K>S,
    max(1,n−1)                             if K=2≤S,
    min(n−1,1+floor(log₂(S−K+2)))          if 3≤K≤S.

The word sufficient concerns the optimal value on feasible data. Testing whether a partial array extends is a separate problem.

For K=2 write u_j=p_j−c_j for nonroot counts. The minimum cost in nodes is

    V₂ = sum_j [ u_j + (h_j−c_j−2u_j)₊ ].

The nonroots all count and each root counts precisely when it takes a child. At every level use the 2u_j nonroot slots first. This is simultaneously feasible by the same downward assignment. Only T(0,j) is needed beyond the short list. Each such j from 2 through n−1 matters. Take a root at j and a nonroot at j attached to a root at j+1, then add a leaf of label 1. In the first table it attaches to j and can use the nonroot. In the second it attaches to j+1. To keep the second attachment feasible, include a second root at j+1 in both tables. The displayed formula increases by one. The only changed raw coordinate is T(0,j).

For 3≤K≤S set W=S−K+1. A vacancy at a slot of label v≥2 can be denoted by the fictitious child 0. A child a<v at that slot creates a loss

    D(v,a) = 2^(v−1) − 2^a,    including 2^0=1 for a vacancy.

The loss is relative to the maximum possible child subtree, whose size is 2^(v−1)−1. Adjacent children have loss zero. By telescoping, the size of a tree rooted at h is 2^(h−1) minus its total loss. Vacancies at label one have loss zero.

Fix an optional corner T(i,j), with i+2≤j≤n−1. Put a=i, b=i+1, c=j, d=j+1, q=2^j and U=2^i. Here d is a label only. Changing this single coordinate transfers equal counts between the two pairs of slots

    x = D(c,b) = q/2−2U,       t = D(d,a) = q−U,
    y = D(c,a) = q/2−U,        z = D(d,b) = q−2U.

The pairs are (x,t) and (y,z), with x+t=y+z. For i=0 the missing row is a vacancy. This is exactly mixed-difference inversion, with every row sum unchanged.

If x≥W, all four choices force a tree below K by themselves. In a rational forest, clear denominators and exchange the required child subtrees between the two parent slots. Their labels are lower than both parents, so no cycle can appear, even if the parents are in the same component. The affected trees stay small and their total size is unchanged. The reverse exchange proves equality of the two optima. Rational approximation on the polytope of feasible table pairs with matching other coordinates gives the real case, since the finite linear-program value is continuous and piecewise linear on the cone. Invariance under each excluded coordinate implies invariance under jointly dropping them. On the interior, connect points of the same fiber by small coordinate steps along the line segment. For boundary points first mix both with the same strictly feasible table and then pass to the limit.

Conversely every coordinate with x<W<t matters. Construct two trees with root n, one containing the marked y slot and the other the marked z slot. Start full, exchange the chosen adjacent child for the prescribed smaller full subtree or vacancy, and prune leaves away from the marked edge until the two losses are respectively max(W,y) and max(W,z). Such pruning is possible. The marked parent and its required child on a shortest adjacent path need at most n−j+2 nodes for y and n−j+1 for z, with one less if the child is absent. If n=j+1, H=K−1=S−W>U, so H≥3 for i>0 and H≥2 for i=0. If n>j+1, H>S−q+U easily dominates the path lengths. Both trees are small. Swap the marks to x,t. If the new table were a mixture of small trees, each root would still be n and the total root intensity would be two. Every small tree containing r copies of t loses at least W+r(t−W), since r t already suffices for r≥1. Required total loss is at least W+t, strictly above max(W,y)+max(W,z) by x<W<t and x+t=y+z. Thus the optimum changes from zero to a positive value. The same argument applies to real intensities. Zero rows can be removed as a concern by perturbing both tables toward the same interior one.

At fixed width w the smallest x is achieved at i=0 and equals 2^(w−1)−2. The largest width with x<W is the third line of the bandwidth formula. At that width the i=0 witness automatically satisfies W<t. If w=n−1 then t=S−1 and W≤S−2. Otherwise maximality gives W≤2^w−2<t. This proves sharpness including all boundary cases.

## 4. Additional checks on the examples

For n=3 the two arrays in the programme both have |m|=5 integer nodes, two roots, and the same row sums and diagonal. The largest-tree formula gives respectively one and zero forced four-node trees. The first law has masses 4/5 and 1/5 on ambient dimensions eight and two. The second has masses 3/5 and 2/5 on dimensions six and four. Their common reciprocal optimum is 2/10.

For the dimension-six example, the two units at n give two one-child roots. The extra isolated roots at levels 2 through n−2 are inert. In A every label-1 unit belongs to a tree with a nonroot at n−1, hence the tree has size 2+r if it includes r=1 or 2 such units. Each counts at least 2r nodes above the cutoff. The nonnegativity of the individual cells makes the support argument valid under mixtures. Doubling the table realizes one such tree with r=2 and no further large trees. The optimum 2/(n+1) follows. In B the two attachments are separated between the two roots, so the optimum vanishes. No raw coordinate except T(0,n−1) changes.

## 5. An exact test for a minimal observation space

For every cutoff there is a finite exact classification even without an elementary formula for all indices. It covers aggregate readings too. In the original price space of triangular matrices define

    P_K = {y : y·T ≤ |T| 1[|T|≥K] for every tree table T}.

Use the vertices of this polyhedron in the original price coordinates. Do not substitute the vertices of an arbitrary extended formulation. Let B denote the span of the known short readings, including normalization. For a proposed additional family of linear readings with span A, the following are equivalent.

1. The optimum is the same for all feasible normalized tables agreeing on those readings and on the short list.
2. Every vertex of P_K belongs to A+B.

Indeed the full table cone is full dimensional. For instance choose all strict off-diagonal entries positive and all diagonal entries sufficiently large. The recession cone of P_K is the negative dual of this cone, so P_K is pointed. Its support function on feasible m equals the maximum of its vertex functionals. This proves sufficiency. At any vertex choose a basis of active tree columns and add them with strictly positive coefficients. The resulting table m is in the interior of the cone and the vertex uniquely maximizes there, also on a neighborhood. If the vertex has a nonzero pairing with a vector annihilated by A+B, small perturbations along that vector change the value without changing any reading. Rescale to |m|=1/2. This proves necessity.

In particular, a raw coordinate matters exactly when at least one vertex has a nonzero mixed price on its four cells, using zero price on the missing row. All such coordinates together are the unique least sufficient set of raw coordinates relative to the short list. Their necessity allows every other raw coordinate to remain known. The least number of freely chosen extra linear queries is the dimension of the span of the vertex prices modulo B. This is an enumeration criterion, with no efficiency claim. For K=S the signed marked-root price has coefficient one on every unknown second-diagonal corner before conversion to probability. Both signs are attained, and the positive side has interior by mixing the full tree with a small strict table. Thus one aggregate suffices there and every second-diagonal individual reading is indispensable.

## 6. An exceptional equality for the individual tests

The sufficient bandwidth is not generally a description of all essential entries. Here is one reason. Suppose

    W = x+t = y+z,    and either S≥4q or x=0 and S≥2q.

Then this corner is irrelevant. For example n=6, i=0, j=3, K=24 has S=32, q=8, losses 2,7,3,6 in paired order and W=9. Its x is strictly positive. This example is outside a test limited to n≤5.

A placement lemma is useful. Every multiset of positive loss tokens with total D≤S/2 can be installed in one n-root tree, completing every other slot with the adjacent label. Process parent levels downward. At a level v a higher defect displaces at most twice its own loss in units of capacity, since the full missed slot has weight 2^(h−1) and the loss from any nonadjacent choice there is at least 2^(h−2). Each requested nonadjacent slot at v similarly needs capacity at most twice its loss. Thus the requests fit inductively. More explicitly, a slot of level v accounts for 2^(v−1) of the original S capacity, and all descendants at level v displaced by a higher slot have total capacity at most the capacity of that higher slot. Completing unmarked slots by adjacent children supplies the full remainder.

In the exceptional parameter range every inclusion-minimal multiset of positive losses reaching W fits. A token ≥W on its own always fits. If the total exceeds S/2 then every token exceeds S/2−W by minimality. For S≥4q, this exceeds q/2 since W<3q/2. The largest loss below W is at most q, as the next possibility above q is 3q/2. If there is a q token the set needs at most one more and their total fits the placement lemma. Otherwise every token uses a slot at d=j+1. There are at most three by minimality and at least four slots are available. For the remaining case x=0, S=2q, one has q=4U and W=3U. If the total exceeds q then all tokens exceed U. They are at c or d only. Two at d suffice, and one at d together with one at c suffices. If all are at c at most three are needed and four slots exist. Each indicated configuration fits directly.

To prove invariance work at an interior table whose optimum V_K is positive. Minimize the total price w of the complementary objective, the maximum mass in nodes on small trees. Thus w is nonnegative on all trees, and at least the tree size on every small tree. Write w as nonnegative prices of cells and unused slots by the Farkas representation above. An optimal decomposition has a large tree of zero price. Here W<S/2, so the tree is rooted at n. A missing adjacent cell at a level v would require loss at least S/2 by the same displaced-capacity argument. Thus every adjacent edge, the n-root and label-one vacancies have zero price. Each lower root costs at least its full possible size, by considering its complete tree. Consequently any positive price for a nonadjacent edge or a vacancy above level one must be attained on a tight small n-root tree using that token. Otherwise that price could be lowered a little, using finiteness and strict positivity of its count in the interior table. A lower-root tree with that token has strict slack.

Write π(e)=D(e)+w(e) for the adjusted price of a loss token. For an n-root small tree its sum is at least S. By the placement result and nonnegativity, this inequality holds for every multiset with loss at least W, even if the entire multiset does not fit. If a pair of token types e,f has losses adding to W, then π(e)+π(f)=S. The lower bound has just been proved. In case of strict excess neither can have zero original price. For example if w(f)=0, a tight small tree at e would have residual loss at least D(f), hence residual adjusted price at least π(f), a contradiction. Now remove one copy of e from its tight tree and one copy of f from its tight tree. Together the remaining tokens have loss at least W and price 2S−π(e)−π(f)<S, also impossible. If one loss is zero, the other is W and necessarily has price S by the singleton inequality and tightness. Subtracting the equal loss sums gives equality of the two paired original prices. Thus the optimum has zero slope along this coordinate on all positive interior pieces. On the zero pieces the same conclusion is automatic. Continuity extends invariance to the whole cone.

## 7. Literature boundary

The graph interpretation has a familiar predecessor. Sending a unit along a descending nonroot edge creates two units of capacity at its new label. This is a gain-two flow on an acyclic network with variable source injections from roots and a disposal option. The general framework is described in [Strongly Polynomial Algorithms for Generalized Flow Maximization](https://people.csail.mit.edu/frankc/pubs/strong_poly_gen_maxflow.pdf). The particular probability cost depends on the size of each component after decomposition. A linear objective on the original aggregate flow alone cannot encode that dependence, as the nonaffine positive-part formula already shows.

The conversion of recursive optimization to a linear description also has an established general literature. [Martin, Rardin and Campbell, 1990](https://doi.org/10.1287/opre.38.1.127) develop a polyhedral approach to dynamic programming on directed hypergraphs. The compact dual above needs only the direct induction on labels. No binary integrality assertion for repeated subproblems is being borrowed.

[Amini and Gierczak](https://arxiv.org/abs/2404.01971) study combinatorial rank descriptions for flag arrangements, and [Alonso-González, Navarro-Pérez and Soler-Escrivà](https://arxiv.org/abs/2111.00910) study distance vectors for flags. The readings and the objective must be stated explicitly in any comparison. The identification of the exact tail cost and its bandwidth are the claims to compare separately. The rounding certificate in §8 uses the familiar mixed-integer rounding idea. See [Marchand and Wolsey, 1998](https://webdoc.sub.gwdg.de/ebook/serien/e/CORE/dp9839.pdf) for the general method. The choices of periods, construction of tight trees, and exceptional equality require additional arguments. These checks do not certify priority.

## 8. Complete individual rule

Here is the closed classification relative to the exact short list, retaining all the other individual entries. Write H=K−1. Retain S, W=S−H, q=2^j, U=2^i and the four losses x,y,z,t from §3. In particular

    x=y−U,    z=2y,    t=2y+U,    x+t=y+z=3y.

For 3≤K≤S the coordinate T(i,j) is essential precisely when

    x < W
    and it is not the case that
    W=3y and [S≥4q or (x=0 and S≥2q)].

For K=2 exactly the optional first-row corners matter. For the constant tails none matter. In particular the equality exception requires attention to the number of levels above j. Ignoring that qualification gives a false rule. All essential entries together suffice by §3 or §5.

The necessity of the displayed conditions follows from §§3 and 6. The rest of this note proves sufficiency. A witness consists of two tables differing only in the indicated corner. Most witnesses have two roots of label n and no other roots. The first table admits a decomposition into small trees of size at most H. The exchanged table has none. Since the small-tree hull is finite after normalization, its minimum upper-tail probability is then strictly positive. We may use a smaller active ordered set of labels in a witness. Inserting missing labels as zero rows and columns preserves the cost because every tree in a representing mixture must respect those zeros. In the constructions below both parent labels stay consecutive and the same holds for both child labels, with the vacancy convention when a=0. Thus the exchange still changes just the specified T(i,j) in the original problem.

### 8.1 A rounding certificate

Use a period h≥2 that is itself an available positive loss. Optionally prescribe one extra loss G>t, called the background loss below. If omitted set G=0. Write

    W−G = l h + r,      l≥1,     0<r<h.

If G is present require G≥(l+1)h. Price an ordinary loss a by

    φ(a) = floor(a/h) + min(1,(a mod h)/r).

If the background is present give a token of size G price l+1 instead. The ordinary function is nondecreasing and subadditive. For the latter, two remainders summing to less than h use subadditivity of the truncated linear function. With a carry, if both remainders exceed r the right side is already two. If just one exceeds r, the new remainder is at most the smaller one. If neither exceeds r, their sum divided by r is at least one plus the new remainder divided by r.

A small n-root tree costs at least l+1 without a background and at least 2(l+1) with one. In the latter case two background tokens suffice, one leaves ordinary loss at least W−G, and zero leaves ordinary loss at least W≥(l+1)h+(W−G). This proves the bound regardless of how different components distribute the background.

Choose the more expensive of the two pairs (x,t) and (y,z) when their total prices differ strictly. For each marked loss a of that pair, include one such loss and the background token if specified. Fill the remaining deficit according to the rule below.

    l−floor(a/h) tokens of loss h,
    max(0,r−(a mod h)) tokens of loss 1.

When the counts are nonnegative and the slots available this gives exactly the required price and total loss at least W. The two marks can be exchanged by switching their attached subtrees, with vacancies allowed. The new total price is too low for any all-small mixture. Root labels and root counts are unchanged. The total price is a linear functional of the table because the number of vacancies at each level is 2p_j−h_j. Here the column sum h_j has its original meaning and is unrelated to the period h.

For a positive attainable loss a let C(a) be the least power of two strictly greater than a. Then C(a)−a is a power of two. Conversely this test identifies exactly the possible losses whose C(a) is no greater than S. Each such loss occupies a slot of capacity C(a). Sufficient room for any list is guaranteed by

    sum C(a) ≤ S,

with occurrences counted repeatedly. The proof is the descending-slot proof of §6, now charging the whole lost slot to each request. In particular units cost two each in this room check. These claims use only integer arithmetic and no solver.

### 8.2 The basic period and its space bound

Take h₀=y if x>0 and h₀=t otherwise. Its value divided by U is an odd number at least three. If x>0, set h=y. For every nonzero remainder,

    φ(x)+φ(t)−φ(y)−φ(z)
      = min(1,x/r)+min(1,U/r)−1 > 0,

because x and U are positive with sum y>r. If x=0 and h=t, the pair (y,z) is strictly dearer by the same argument using y+z=t. The marked prices remain ordinary in the presence of G>t.

First suppose S≥2q, t≤W≤S/2 and h₀ does not divide W. With G=0 the basic period works. To check room write m=S/q, a power of two. For x>0 we have U≤q/8, h₀≥3q/8, l≤4m/3 and l≥2. The two capacity sums are exactly

    (l+1)q/2 + 2(r−x)₊,       l q/2 + 2(r−U)₊.

They are bounded by (l/2+3/4)q and (l/2+1)q. For m≥4 both fit. For m=2 one has l≤2 and both fit as well. When x=0 the two sums are

    (l+1/2)q + 2(r−U)₊,       (l+1)q + 2(r−2U)₊.

Here l≤2m/3 and each sum is at most (l+3/2)q. This works for m≥4, using l≤2 at m=4. At m=2, l=1 and r≤U.

The following convenient bound applies also in the presence of a background G. Put R=W−G. When h=h₀, the ordinary tokens in either tree use at most

    4R/3 + 8t/3

units of capacity. Indeed C(h₀)≤4h₀/3, the marked site costs at most 2t, and the unit losses cost at most 2r. Combining these gives 4(R−r)/3+2t+2r.

### 8.3 Multiples of the basic period when W≤S/2

Suppose t≤W≤S/2 and h₀ divides W. The case W=3y has already been excluded here. Put Y=y/U=q/(2U)−1 and P equal to the largest power of two at most W. Since h₀ has a nontrivial odd factor, W cannot itself be a power of two. In particular S≥4P.

If Y≥7 and P≥4t, take h=h₀. Choose G by the following rows in order. If Y=1 or 3 the same rule applies for P≥8t.

| Condition | G for Y≥7 | G for Y=1 or 3 |
| --- | --- | --- |
| W>2P−h₀ | 3P/2 | 7P/4 |
| P+t≤W≤2P−h₀ | P | P |
| W<P+t | 3P/4 | 7P/8 |

Each value is a permitted loss, larger than t and indivisible by h₀. For the first column the odd factor of h₀/U is Y≥7. For the second it is three. The residual R is at least t and R+h₀≤G in each row. These follow respectively from P/2≥2t or P/4≥2t at the upper end, from the endpoints of the middle interval, and from P/4≥t or P/8≥t at the lower end. Thus r is nonzero and the background condition holds. In the first row R≤P/2 and C(G)=2P. In the second R≤P and C(G)=2P. In the third R≤P/2 and C(G)=P. The space bound in §8.2 gives total capacity at most 4P in all three cases.

For the remaining multiples put a=W/h₀. The finite table gives pairs (h/U,G/U) in order of increasing a, with a zero denoting no background. All 33 entries are integer tests. The companion script verifies them at the least power-of-two S≥2W, after division of all lengths by U. The room used by the unit fillers scales linearly even though their individual loss stays one.

| Y | Values of a | Pairs in order |
| --- | --- | --- |
| 1 | 2 through 10 | (4,0), (8,0), (3,7), (14,0), (16,0), (4,0), (4,14), (3,16), (28,0) |
| 3 | 4 through 12 | (8,0), (12,0), (15,0), (16,0), (7,0), (24,0), (24,0), (30,0), (32,0) |
| 3 | 13 through 21 | (12,0), (12,0), (14,0), (15,0), (48,0), (48,0), (7,30), (56,0), (60,0) |
| 7 | 4 through 9 | (16,0), (28,0), (32,0), (6,0), (48,0), (56,0) |

For Y≥15 let M=Y+1. The only remaining indices are 4 through 8. The table below is a symbolic calculation in units U, with G=0. The sign is that of the price of (x,t) minus the price of (y,z). The last two columns are the capacity sums divided by U for the selected pair in order.

| a | h/U | l | r/U | sign | first | second |
| --- | --- | --- | --- | --- | --- | --- |
| 4 | 2M | 1 | 2Y−2 | − | 7M−6 | 6M |
| 5 | 4Y | 1 | Y | − | 5M | 6M |
| 6 | 4M | 1 | 2Y−4 | − | 11M−10 | 10M |
| 7 | 3M/2 | 4 | Y−6 | + | 9M | 9M−12 |
| 8 | 6M | 1 | 2Y−6 | − | 11M−14 | 10M |

For example at a=7 the two smaller losses have scaled residues Y−1 and Y, and the two larger have residues (Y−3)/2 and (Y−1)/2 modulo 3M/2. For Y≥15 the first two saturate the price and the latter two are below its cap. In each of the other four rows the period exceeds every marked loss, with y≤r<z, so the second pair is strictly dearer. Substitution in §8.1 gives the displayed capacities. The minimum allowed S/U is 8M at a=4 and 16M otherwise. Completeness follows because the smallest power of two at least 4t is 8MU for Y≥7. In the small cases Y=1,3 the smallest power of two at least 8t is respectively 32U,64U. The lower endpoints of the table follow from W≥t and W≠3y.

### 8.4 Removing spare upper levels

It remains to handle small K without presuming W≤S/2. Start with H≥q. Use as many active levels as needed to make the full size A the least power of two strictly above H. Thus A≥2q and 0<W₀=A−H≤A/2. If W₀>x and W₀≠3y we are done by §3 when W₀<t and by §§8.2–8.3 otherwise. When W₀=3y the hypotheses of the exception at size A hold automatically. Indeed if x>0 then 3y>q so A≥4q. When the original corner is essential according to the stated rule, A is then strictly smaller than S. The same strict inequality A<S holds if W₀≤x since the original W exceeds x.

In either remaining case add one upper level, using size 2A and loss threshold A+W₀. Write m=A/q≥2.

* If W₀=3y then A+W₀ is indivisible by h₀. For x>0 the basic quotient l is at most 8m/3+3, with m≥4. For x=0 it is at most 4m/3+1. The two explicit capacity formulas in §8.2 fit within 2mq for m≥4. For x=0 and m=2 one has l=3, r=2U, and both sums equal 4q.
* If W₀≤x then x>0. In the nonmultiple case l≤8m/3+1. The same two formulas fit. At m=2 use l≤6. In the multiple case the leading power P is A, with W=A+W₀<P+t for this reduced problem. For m≥4 with Y≥7, or m≥8 with Y=3, use the last background row of §8.3. The ordinary part has l≤2m/3+1, from R≤A/4+x and h₀≥3q/8. It fits within mq by the formulas in §8.2, and C(G)=A. For m=2 with Y≥7 the only possible quotient a is 5 and the choice h=4y, G=0 uses capacities 5MU and 6MU, both below 4q. For Y=3 and m=2,4 the only possible a are 6,11 respectively. The table choices use capacities (20,24)U and (36,40)U, below 4q and 8q respectively.

This extra-level step avoids introducing an artificial exception by compressing a longer list.

### 8.5 The last two levels and the low cutoff

Suppose H<q. If U<H<q/2+2U use size q, for which x<q−H<t. If 3≤H≤U, delete lower levels strictly below a until the new power U' satisfies U'<H≤2U'. Keep both marked child labels and both parent labels. The new q' is at least 4U'. Again x'<q'−H<t'. When H=2 and i≥1 an explicit alternative works. Use two roots at d, a c node under one, a b node with two a children, and two more a leaves. Let c take b and one a, and put the last a under the other d. Or let c take the last two a leaves and put b under the other d. Both c and b have all slots filled in any realizing forest, by equality in their capacities. All a nodes are leaves, and both roots are used. The forced tail costs in eight nodes are six and eight, respectively. Only the designated coordinate changes. For i=0 the earlier strict interval already covers H=2.

The remaining range is q/2+2U≤H<q. It requires x>0 and S≥2q. Use size 2q. Here q<2q−H≤q+x. Unless the loss threshold is 3y, use h=y without background. Either l=2 and the explicit bounds of §8.2 fit, or l=3 and r≤U, giving capacity at most 2q in both trees.

Finally consider H=q/2+3U, so that the size-2q loss threshold is exactly 3y. This case does matter. The following witness explains the qualification in the exception. Every root is at j+2, with its single child at d. The two slots of this child have weights equal to one plus their subtree sizes, or one for a vacancy. These weights sum to the tree size. Call an edge charged when it has child b and parent v strictly between b and c. Since x>0, one has q≥8U.

In a c subtree, omitting b gives maximum weight q/2. Each of its two slots can have any weight from U to q/4 in multiples of U without using b. To see this, start with a full a subtree of weight U (an empty slot if a=0), and form larger subtrees with levels a+2 through c−1, choosing either that base or the sum of two previously achievable weights. With b permitted, each charged edge can add at most U to the no-b bound, by replacing its b subtree by a full a subtree. A direct b child of c has weight at most 2U≤q/4, so it needs no charge. Thus a c subtree has weight at most q/2 plus U times its number of charged edges.

Build one tree with two c children of d. Among their four slots choose one marked y of weight U and choose the other three to total q/2+2U without b. The range above allows this, since q≥8U. Build a second tree with a marked z slot of weight 2U at d and one c slot of weight q/2+U, obtained by taking the maximum without b and replacing one internal a subtree by a full b subtree. This uses exactly one charged edge. Both trees have size H. After exchange to x,t no all-small mixture is possible. Every component in such a mixture would still have size exactly H by the mean, and each root would still have a d child. Each t has weight at most U, so its sibling must have weight at least q/2+2U. It must be a c subtree with at least two charged edges. Two t slots cannot occur together. There is only one unit of charged edges for one unit of t. This contradiction closes the classification.

## 9. Verification and status

**Proved here under the stated finite protocol.** Sections 1–6 contain direct arguments for splitting, costs, the compact dual, exact bandwidth, determination by arbitrary linear measurements and the exceptional equality. Section 8 gives a proof of the complementary cases of the individual rule. The proof includes a finite arithmetic certificate of 33 entries. It uses the combinatorial realization of the exact complementary chart, which follows from Theorems 5.2 and 8.1 of the article and does not require the existence of an arithmetic model.

**Reproducible checks.** Run the command below from the reader root, with assertions enabled.

    python3 -IB src/notes/check_cutoffs.py 14

The script checked all 33 finite certificates, including the complete ranges of indices. It also evaluated the five symbolic families at 385 parameter choices and checked the reduction and witness arithmetic for 1,096,996 triples of corner and cutoff parameters through n=14. This includes 231 predicted equality exceptions and 220 uses of the charged-edge branch. For rounded certificates the script checks prices with integers scaled by r, counts slot capacities and independently installs the tokens by descending levels. If a loss a uses a slot of capacity C and creates a child, each of its two slots has capacity (C−a)/2. A positive and a negative control check that a loss of four at capacity eight leaves room for two unit losses but no further loss of two. The cases classified by graph arguments alone are routed to their corresponding branches. The grid is a check of the formulas and reductions. It does not enumerate all flag triples or independently solve every primal program. The proofs of the symbolic and graph cases are mathematical arguments in this note.

**Limits.** No unproved numerical conjecture is used as a premise. These are written proofs and finite arithmetic checks, without proof-assistant certification. The classification concerns exact single-selector data, all other individual entries retained and known feasibility. It does not address perturbations of the complementary pairs, other choices of selector, independent thresholds for the two opponents, or unconstrained three-flag tensors. The literature check establishes related methods and leaves publication priority unsettled.
