# Linear measurements of a tail probability

This supplement gives an exact covering formula across the upper half of the size range, a dimension bound of matching order **at every cutoff**, and exact finite rank certificates. All readings in this note are fixed real linear functionals of a feasible full table. Each answer is required for all such tables, with the short list already available. Adaptive decision trees and approximate recovery are outside this statement.

## 1. Results and notation

Write \(S=2^{n-1}\), \(K=\lceil L/2\rceil\), \(W=S-K+1\) and \(N=\binom{n-1}2\) for \(n\ge2\). Denote the minimum number of additional linear readings by \(r(n,K)\). The short list spans all row totals \(p_i\) and diagonal cells \(c_i\). The projection of a cell-price vector \(y\) modulo this span can therefore be written
\[
      Y_{ij}=y_{ij}-y_{in},\qquad 1\le i<j<n .
\]
The quantity \(r\) is the dimension of the span of these projections over the dual vertices of the tree programme. Here are the conclusions.

* The constant ranges have rank zero. At \(K=2\le S\), the exact rank is \(n-2\).
* **For every \(3\le K\le S\)** the rank is \(\Theta((1+\log_2 W)^2)\) with absolute constants. Thus the upper half of the size range can need very few linear readings while the entire lower half above \(K=2\) requires quadratic order in \(n\).
* **For \(K>S/2\), \(3\le K\le S\)** the exact value is the rank of a covering problem depending only on \(W\). This smaller problem gives explicit linear combinations forced on every sufficient family. Formula (4) below gives a closed count for \(W\le512\), certified with integer arithmetic. The upper bound works for arbitrary \(W\).
* For \(3\le K\le\min(16,S/2)\) the rank equals \(N\). Together these results give exact ranks for all \(n\le6\) and every cutoff.

The count for \(W>512\) beyond the covering reduction and the exact rank for \(16<K\le S/2\) in general are left unsettled. No claim of priority is intended.

At \(K=2\), use the formula in [§14](../../hidden-dimension.pdf#page=24) of the article. Each sign pattern of \(h_j-c_j-2(p_j-c_j)\) for \(2\le j<n\) occurs on an open set. First use only adjacent nonroot cells \(m_{j-1,j}=a_j>0\). Choose them downwards to make \(a_j-2a_{j+1}\) have the prescribed signs. Add tiny amounts to the other edges and choose the diagonal sufficiently large. The signs at the endpoints are fixed. Subtracting slopes across these chambers forces every \(h_j\), \(2\le j<n\), modulo the short list. These are independent by triangular differences of \(T(0,j)\). There is no optional reading when \(n\le2\).

## 2. Exact formula above half capacity

Throughout this section \(n\ge3\) and \(1\le W\le S/2\). A positive loss at a slot of parent \(j\) with child \(i\le j-2\) is
\[
 e=2^{j-1}-2^i,\qquad
 z_e=\begin{cases}m_{ij}&i>0,\\2p_j-h_j&i=0.\end{cases}
\]
A zero child is a vacancy. Each positive loss identifies a unique type, with slot capacity \(C(e)=2^{j-1}\), the least power of two strictly exceeding \(e\). Adjacencies and vacancies at label one have zero loss. Write
\[
 D=D(W)=\{2^v-2^u<W:0\le u<v\},\qquad Z=\sum_{e\ge W} z_e
\]
where the latter sum is over available losses. Every member of \(D\) occurs at these labels. Let
\[
 Q_W=\{\pi\in\mathbb R^D_+:\pi\cdot a\ge1
       \text{ for all }a\in\mathbb Z_+^D\text{ with }\sum e a_e\ge W\}.
\]
Only inclusion-minimal covers are needed, a finite set. At \(W=1\) use the unique empty vector. Then
\[
 \boxed{P_L(m)=2S\left[c_n-Z-\min_{\pi\in Q_W}\sum_{e\in D}\pi_e z_e\right]_+.} \tag{1}
\]

**Packing lemma.** Every inclusion-minimal cover of loss \(W\) by available positive losses, including a singleton of loss at least \(W\), fits disjointly in a full tree of size \(S\). Indeed, if the sum of its slot capacities exceeded \(S\), removing a smallest capacity would leave sum at least \(S\) by divisibility. The remaining losses would still total at least \(S/2\ge W\) since \(e\ge C(e)/2\). Reserve the requested disjoint dyadic blocks in decreasing order in the full tree. Each earlier block is a union of blocks at the current scale, so the size test suffices. Replacing the full subtree in each reserved slot by the indicated smaller full child or vacancy creates exactly those positive losses.

**Proof of (1).** Use the complementary objective in [§12.3, equation (3)](../../hidden-dimension.pdf#page=21) of the article. A dual price \(w\) for maximal small-tree mass obeys \(w(T)\ge0\) on every tree and \(w(T)\ge |T|\) on each tree of size below \(K\). Thus
\[
 P_L/2=|m|-\min_w w(m).
\]
By the tree-cone description, a price nonnegative on every tree is a nonnegative linear combination of cell counts and vacancy slacks. In this representation prices of cells, vacancies and roots refer to their separate coefficients.

Extend a feasible \(\pi\) by \(\pi_e=1\) for \(e\ge W\). Give the lower roots \(j<n\) price \(S_j=2^{j-1}\), give positive loss tokens price \(S\pi_e-e\), and charge zero for the remaining cells and vacancies. These prices are nonnegative. In fact \(\pi_e\ge1/\lceil W/e\rceil>e/S\) for \(e<W\). Every lower root already covers its maximal size. On a small top-root tree the adjusted prices \(S\pi_e\) sum to at least \(S\), and the size is \(S-\sum e z_e\). These observations prove dual feasibility. Subtraction from \(|m|\) gives the right-hand functional of (1) before clipping and doubling.

For the converse take an interior table with positive tail. Complementary slackness gives a large tree of zero price in an optimal decomposition. Its size exceeds \(S/2\), so its root is \(n\) and a path uses every label consecutively. Without this height the one root slot and two nonroot slots allow at most \(S/2\) nodes. Hence the top root, every adjacency and the bottom vacancy have price zero. Full lower-root trees imply lower-root prices at least \(S_j\). Write \(v_e\) for the coefficient of each positive loss token. The packing lemma applied to small top-root trees implies \((v_e+e)/S\in Q_W\) on \(D\), with adjusted prices at least one above the cutoff. Replacing lower-root and high-token prices by the indicated lower bounds can only decrease the dual cost. This gives the other inequality. If the tail vanishes the first inequality and clipping already prove equality. Continuity extends the result to the boundary. This argument avoids a simultaneous packing assumption on arbitrary residual trees.

## 3. Exact rank reduction and forced linear combinations

For the same upper half range,
\[
       \boxed{r(n,K)=\dim\operatorname{span}
                    \{(1,\pi):\pi\text{ a vertex of }Q_W\}.} \tag{2}
\]
Indeed each vertex of \(Q_W\) can be exposed by a strictly positive count vector on \(D\). All prices are strictly positive by the repeated-coin bound, so take the sum of a basis of tight cover rows. Choose all high losses positive, take \(c_n\) sufficiently large for the bracket in (1) to be positive, and prescribe positive lower diagonals. Descend from label \(n\), filling with adjacent children all slots remaining after the specified positive losses. Increasing \(c_n\) makes every adjacency positive and gives positive bottom slack. The table is strict and these coordinates can vary on an open set. Thus the exposed linear functional is required. The same argument includes the empty vertex.

For injectivity modulo the short list consider a linear combination of price functionals with coefficient sum \(a\). Its slot coefficients, ignoring the common sign and factor, are \(a\) on losses at least \(W\), the combined prices on \(D\), and zero on adjacencies. If it belongs to the short span, every mixed swap in [§14](../../hidden-dimension.pdf#page=24) of the article vanishes. Hence consecutive child-price differences for child indices \(i,i+1\) are independent of the parent whenever both children are available. At parent \(n\) all nonadjacent slots have the same coefficient \(a\) since the least positive loss there is \(S/2\). It follows that every slot price at every lower parent is zero, by comparison with its adjacent slot. If \(W<S/2\), the loss \(S/2-1\) at parent \(n-1\) forces \(a=0\). If \(W=S/2\), the loss \(W/2\) there has price \(1/2\) at every vertex by the next paragraph, again forcing \(a=0\). This proves injectivity.

Every vertex is coordinatewise minimal, so each coin belongs to a tight cover. For \(d,e\in D\) with \(d+e=W\) we have
\[
                        \pi_d+\pi_e=1. \tag{3}
\]
The cover inequality gives one direction. If the sum exceeded one, remove one copy of \(d\) and one of \(e\) from their respective tight covers, using two copies when needed. The combined residual loss is at least \(W\) while its price is below one. This also proves the self-pair identity.

Let \(b(W)\) count unordered complement pairs, including self-pairs, in \(D\). An explicit sufficient list consists of the following readings.

* Take \(Z+\sum_{d<e,\ d+e=W}z_e+\tfrac12 z_{W/2}\), omitting the self term unless its coin exists.
* For every strict pair include \(z_d-z_e\) with \(d<e\).
* Include each unpaired count separately.

For \(W=6,14,30\), replace \(z_1\) and \(z_2-z_{W-2}\) in this list by \(z_1+2(z_2-z_{W-2})\). The exact certified result is
\[
 \boxed{r(n,K)=1+|D|-b(W)-\mathbf1_{W\in\{6,14,30\}}\qquad(1\le W\le512).} \tag{4}
\]
The expression on the right is an upper bound for every \(W\). In the verified range every sufficient family must span the displayed list modulo the short list, since its length matches the rank. For example the ranks for \(W=1,\ldots,16\) are
\[
 1,1,2,2,3,2,4,4,5,5,6,6,7,5,7,7.
\]

**The exceptional equation.** For those three \(W\), every minimal price satisfies \(\pi_2=2\pi_1\). Replacing a two by two units in a tight cover gives \(2\pi_1\ge\pi_2\). A tight cover containing at least two units gives the reverse inequality. Otherwise a tight cover of the unit has one unit and a remainder \(T\) of exact loss \(W-1\) because the unit has positive price. For every such partition by nonunit coins, the doubled multiset \(2T\) contains a submultiset of loss \(W\). Its complement together with one two also has loss \(W\), hence \(2-2\pi_1+\pi_2\ge2\). The finite partition counts are respectively 1, 12 and 230. The supplied verifier checks the subset statement on all of them. The same extra equation fails already at \(W=62\) by the rank test. Extrapolation along \(2^k-2\) would give an incorrect formula.

**Lower certificates for (4).** Order the coins arbitrarily. Having fixed prices on a prefix, let \(f(t)\) be the least cost to cover at least \(t\) using that prefix, capped at one, and \(f(0)=0\). The cheapest compatible next price is
\[
 \pi_x=\max_{1\le k\le\lceil W/x\rceil}
              \frac{1-f((W-kx)_+)}{k}.
\]
Higher multiplicities give no stronger bound. This positive maximum comes from an actual tight cover using that coin and earlier ones only, so the resulting tight rows form a triangular basis. The unbounded covering update, performed in increasing \(t\), is \(f(t)\gets\min(f(t),\pi_x+f((t-x)_+))\). The verifier generates orders deterministically from seeded permutations and stops only after enough independent rational rows have been found. No inference is made from failing to find a direction. All divisions in the certificate test use integer arithmetic with denominators cleared.

## 4. A matching order bound at every cutoff

We first prove a uniform lower bound in the wider range \(3\le K\le S\), \(W\le3S/4\). This step does not assume the covering formula beyond its proven range.

Choose powers of two \(Q=2^k\) with
\[
      \tfrac34\log_2 W\le k\le\lfloor\log_2 W\rfloor-5 .
\]
For each \(Q\) consider powers of four \(u\ge4\) with \(u\le Q^2/(16W)\). Set \(h=Q-u\) and \(r_h=W\bmod h\). Keep just
\[
                        u\le r_h\le Q-2u .
\]
There are \(\Omega((\log W)^2)\) retained pairs for sufficiently large \(W\). Indeed write \(W=aQ+b\), \(0\le b<Q\). Then \(a\ge32\) and \((a+2)u<Q/8\). The residue is \(b+au\) before a single possible wrap, and \(b-Q+(a+1)u\) after it. Failure of either displayed bound requires \(au<Q-b<(a+2)u\), up to harmless endpoints. This discards at most one power of four per \(Q\). The candidate count follows from \(Q^2/(16W)\ge\sqrt W/16\).

Use the set \(E\) of all test losses \(Q-2u,Q-u,Q-u/2\) for retained pairs, plus the unit. Each is an available loss. For each retained period \(h\), put
\[
 B_h(x)=r_h\lfloor x/h\rfloor+\min(r_h,x\bmod h),
 \qquad \pi_h(x)=B_h(x)/B_h(W).
\]
The function \(B_h\) is nondecreasing and subadditive. For a carry of two residues reaching \(h\), if one residue is at least \(r_h\) the carried residue is at most the other one. If both residues are smaller, their sum pays for the carry and the remainder since \(h\ge r_h\). The no-carry case follows from truncation. Also
\[
 \pi_h(x)\ge\frac{x}{h\lceil W/h\rceil}\ge\frac{x}{W+h}>\frac{x}{S}
 \quad (x>0).
\]

Restrict to top-root trees using only losses in \(E\). Their aggregate table is a linear function of \((c_n,(z_e)_{e\in E})\) by descending slot balances. On this subcone
\[
            S\left(c_n-\sum_{e\in E}\pi_h(e)z_e\right) \tag{5}
\]
is a lower bound on \(P_L/2\). Indeed a small tree has total loss at least \(W\), and on a large tree the price bound just proved suffices. The restriction on zeros and roots is inherited by every alternative decomposition since all token counts and root counts are nonnegative.

**Why each such functional is forced.** For each \(d\in E\) take one \(d\), then \(\lfloor W/h\rfloor-\lfloor d/h\rfloor\) copies of \(h\), and \((r_h-(d\bmod h))_+\) unit fillers. The price sum is exactly one. Total loss lies in \([W,W+h]\). All nonunit tokens have \(C(e)/e\le128/127\) since \(2u/Q\le1/256\). There are at most \(h\) units, including the designated \(d\) if it is a unit. Hence the sum of capacities is at most
\[
                 (128/127)(W+h)+h<4W/3\le S
\]
because \(h\le W/32\). The disjoint installation gives a small tree tight in (5) containing \(d\). Add all these trees together with an arbitrarily large intensity of full top trees. The bound is attained at that aggregate, with all selected counts positive. It is an interior point in the displayed parameter space because a sufficiently large \(c_n\) also allows a decomposition into single-defect trees and full trees. If a direction annihilates all readings, including the short list, both small perturbations in this direction must have unchanged cost. Normalization works since the short list fixes total mass. Applying the two signs to the tight bound forces the direction to annihilate (5). Consequently every sufficient family spans all those functionals on this restriction, even if some of the prices are not vertices.

**Independent rows.** At each retained \(h\) test the change of slope of a row across its three points, subtracting the left secant slope from the right one. On that interval \(B_h(d)=r_h+(d-h)_+\), giving a nonzero diagonal. The intervals have disjoint interiors and are ordered by their centers. For every earlier interval the row equals \(\min(r_h,d)\), with just one possible kink. Therefore at most one earlier test is nonzero in each row. Join each row to that earlier index if present. The graph is a forest, as the largest vertex on a cycle would need two earlier neighbors. Its larger color class has at least half the indices and gives a triangular submatrix with nonzero diagonal. This proves the required order of rank for the functionals (5).

Passing modulo the short list costs at most \(2n\) dimensions. If \(W>S/2\), this is \(O(\log W)\). If \(W\le S/2\), there is no need to subtract \(2n\), even for very large \(n\). Use instead (2). The same prices on all of \(D\) belong to \(Q_W\) by subadditivity. The indicated tight covers work for every \(d\in D\) as abstract covers, so the prices are coordinatewise minimal. Every minimal price is a convex combination of vertices since the recession cone is nonnegative. The independent rows on \(E\) thus give the same lower bound in (2). Small bounded \(W\) use the nonzero ranks in (2), or one essential coordinate for the finite middle range. For the upper bound use (2) and \(|D|=O((1+\log W)^2)\) when \(W\le S/2\), and \(N\) otherwise.

### Extending the lower bound to small cutoffs

Here is a useful general embedding argument. A vertex price on an ordered label set remains the restriction of a vertex price when any one label is replaced by two consecutive copies. Copy the diagonal and every price between different original labels. On trees without the edge between the two copies these assignments are valid by collapse of the two labels. Choose that last edge price as large as all remaining tree inequalities permit. The upper bound is finite and attained since there are finitely many trees and the edge occurs. The copied prices are forced by lifting a basis of old tight trees using either fixed representative of the duplicated label. The new tight inequality then forces the last edge price. Repeating the operation allows arbitrary nonempty consecutive blocks of copies and fixes every cross-block price.

Suppose \(3\le K\le S/2\). Take the smallest \(m\) with \(S_m=2^{m-1}\ge2K\), so \(4\le m\le n\) and \(S_m/4<K\le S_m/2\). The preceding result on \(m\) labels gives \(\Omega(m^2)\) dimensions. Using representatives including the last label shows that the rank cannot decrease under duplication. On \(m\) labels the raw corner \(T(1,3)\) matters by the individual classification. For \(m=4\) one has \(S_m=q\), and for \(m>4\) the deficit exceeds 6, so neither exceptional case applies. Some vertex therefore satisfies
\[
                 y_{13}-y_{23}-y_{14}+y_{24}\ne0 .
\]
Use \(A+B=n-m\) additional copies, approximately equally split. Replace labels 1 and 2 together by \(A+2\) positions and labels 3 and 4 together by \(B+2\) positions. Vary the boundary of each pair independently, preserving both blocks. Restrict the projected coefficients \(Y\) to the rectangle of the \(A\) and \(B\) interior positions of these two groups. A difference in the first boundary by one position and a difference in the second by one position, applied together to four copied vertices, isolate a single rectangle entry with the displayed nonzero coefficient up to sign. The reference column for \(Y\) stays in its fixed original block and cancels. Arbitrary within-block prices are never used. This proves an additional rank bound \(AB=\lfloor(n-m)^2/4\rfloor\). The maximum of the two bounds is \(\Omega(n^2)\), completing the uniform order result. This last step uses the individual classification only for \(T(1,3)\).

## 5. Exact low-cutoff ranks and controlled finite verification

If the projected rank is full on \(m=n-1\) labels at \(3\le K\le 2^{n-2}\), it is full on \(n\) labels. First duplicate the old highest label. Every old vertex satisfies \(y_{11}=y_{mm}=0\). Indeed a positive combination of a tight basis is interior and has positive bottom-root count and top vacancy. These terms require the singleton trees at each end, so their prices vanish. For the new edge \(n\to m\), zero is feasible. A tree using it can be split into two old \(m\)-root trees, distributing at most two children between them. Their total size is unchanged, and the sum of threshold costs is at most the combined cost. The two-node bound forces the edge price to be at most zero. Thus top duplication gives all old projected directions with zero new column.

Next duplicate the lowest label. The last projected column of these lifted vertices ranges in span over all vectors whose first two entries coincide, by full old rank. The remaining direction exists since \(T(1,n-1)\) matters. Here \(q=S\), \(x=S/2-4<W\) and the exception is excluded. Its mixed swap gives exactly the missing difference in the first two entries of that last column. These two lifts prove the induction step.

The file [vertices.txt](probes/vertices.txt) contains 110 exact vertex rows for the base cases \(n=4, K=3,4\), \(n=5, K=5,\ldots,8\), and \(n=6, K=9,\ldots,16\). Each row gives \(n,K\), a positive common denominator and cell numerators in increasing parent order and then increasing child order, with each diagonal last. The rows were found using floating point linear programming and rational reconstruction. Verification uses only integer arithmetic. In each case [check.py](probes/check.py) enumerates all tree arrays by the one-slot and two-slot recursions. It checks every inequality for every claimed vertex, proves full column rank of its tight constraints, and proves independence of the required projected rows. Together with the induction step this establishes full rank throughout \(3\le K\le\min(16,S/2)\).

Run from the reader root with Python assertions enabled.

```sh
python3 -IB src/notes/probes/check.py 512
```

The run passed. The three tree counts were 27, 169 and 2,874. The largest number of coin orders used at a single \(W\le512\) was 894. Decreasing the numerical argument shortens only the upper-half sweep. The verifier checks the finite witnesses. The reductions, induction and asymptotic theorem use the mathematical arguments above.
