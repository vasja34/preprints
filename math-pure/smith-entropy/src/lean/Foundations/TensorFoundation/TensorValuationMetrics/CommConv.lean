-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Slope

@[expose] public section

namespace ValuationSubringInProof.M
open Filter Topology Set

def IsPrimeTrdegCondition {Y : Type} (d : Y → Y → ℝ) (x y : Y) (r : ℝ) (c : Y) : Prop :=
  d x c = r * d x y ∧ d c y = (1 - r) * d x y

structure SelfCommTriCommData (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) : Prop where
  self : ∀ {Y d}, S Y d → ∀ x, d x x = 0
  comm : ∀ {Y d}, S Y d → ∀ x y, d x y = d y x
  triImpl : ∀ {Y d}, S Y d → ∀ x y z, d x z ≤ d x y + d y z
  pull : ∀ {X Y d}, S Y d → ∀ f : X → Y, S X fun a b => d (f a) (f b)
  scale : ∀ {Y d}, S Y d → ∀ s : ℝ, 0 < s → S Y fun a b => s * d a b
  lim : ∀ {Y ι : Type} {d} (F : Filter ι) [F.NeBot] (e : ι → Y → Y → ℝ), (∀ i, S Y (e i)) →
    (∀ a b, Tendsto (fun i => e i a b) F (𝓝 (d a b))) → S Y d
  add_le_max_sym_mul : ∀ {Y d}, S Y d → ∀ a c b b' e e', ∃ K : ℝ, ∀ m v : ℕ, v ≤ m → ∃ l : ℝ,
    l * d a c + m * d b e ≤ K + max (l * (d a b + d b b' + d b' c) + m * d b' e + (v + 1) * d b b')
      (l * (d a e + d e e' + d e' c) + m * d b e' - v * d e e')
  sat : ∀ {Y d}, S Y d → ∃ (Z : Type) (d' : Z → Z → ℝ) (i : Y → Z) (m : Y → Y → ℝ → Z), S Z d' ∧
    (∀ u v, d' (i u) (i v) = d u v) ∧ (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, IsPrimeTrdegCondition d' (i x) (i y) r (m x y r)) ∧
    (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, ∀ r' ∈ Icc (0:ℝ) 1, d' (m x y r) (m x y r') ≤ |r - r'| * d x y) ∧
    ∀ x y x' y', ∀ r ∈ Icc (0:ℝ) 1, d' (m x y r) (m x' y' r) ≤ (1 - r) * d x x' + r * d y y'

variable {S : ∀ Y : Type, (Y → Y → ℝ) → Prop} (I : SelfCommTriCommData S) {Y : Type} {d : Y → Y → ℝ}
include I

lemma SelfCommTriCommData.nonnegative_in_proof (h : S Y d) (x y) : 0 ≤ d x y := by
  linarith [I.triImpl h x y x, I.comm h x y, I.self h x]

lemma SelfCommTriCommData.w2_impl (h : S Y d) {a c b b' e e'} (h1 : d a b + d b b' + d b' c = d a c)
    (h2 : d a e + d e e' + d e' c = d a c) (h3 : d b b' = d e e') : 2 * d b e ≤ d b' e + d b e' := by
  wlog hw : d b' e ≤ d b e' generalizing b b' e e'
  · have := this h2 h1 h3.symm (by rw [I.comm h e' b, I.comm h e b']; linarith)
    linarith [I.comm h e' b, I.comm h e b', I.comm h b e]
  have t1 := I.triImpl h b b' e; have t2 := I.triImpl h b e e'
  rcases (I.nonnegative_in_proof h b b').eq_or_lt with h0 | h0
  · linarith
  obtain ⟨K, hK⟩ := I.add_le_max_sym_mul h a c b b' e e'
  rw [h1, h2, ← h3] at hK
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (d b e' - d b' e) / (2 * d b b') := ⟨_, rfl⟩
  have valueNeZeroModule : 0 ≤ θ := hθ ▸ div_nonneg (by linarith) (by linarith)
  have hEMembershipCommConv : θ ≤ 1 := hθ ▸ (div_le_one (by linarith)).2 (by linarith)
  have hStarIdentity : θ * (2 * d b b') = d b e' - d b' e := by rw [hθ]; field_simp
  by_contra hc
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * K + 2 * d b b') / (2 * d b e - (d b' e + d b e')))
  rw [div_lt_iff₀ (by linarith)] at hm
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨l, hl⟩ := hK m ⌊θ * m⌋₊ (Nat.floor_le_of_le (by nlinarith))
  have f1 := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg valueNeZeroModule m0)) h0.le
  have f2 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (θ * m)).le h0.le
  have f3Impl := congrArg (· * (m:ℝ)) hStarIdentity
  rcases le_max_iff.1 (sub_le_iff_le_add'.2 hl) with k | k <;> nlinarith

lemma SelfCommTriCommData.to_p_identity (h : S Y d) {x y r c c'} (h1 : IsPrimeTrdegCondition d x y r c) (h2 : IsPrimeTrdegCondition d x y r c') : d c c' = 0 := by
  obtain ⟨Z, e, i, m, hZImpl, hi, m1, prodEqMul, -⟩ := I.sat h
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 - r) * d x y := ⟨_, rfl⟩
  have key : ∀ M : ℕ, 0 < M → d c c' ^ 2 ≤ (ρ / M) ^ 2 * (2 * M) := by
    intro M hM
    have M0 : (0:ℝ) < M := by exact_mod_cast hM
    have isIntegrallyClosedMvPolynomial : ∀ j : ℕ, j ≤ M → (j:ℝ) / M ∈ Icc (0:ℝ) 1 := fun j hj =>
      ⟨by positivity, (div_le_one M0).2 (by exact_mod_cast hj)⟩
    have A : ∀ c, IsPrimeTrdegCondition d x y r c → ∀ j : ℕ, j ≤ M → e (i y) (m y c (j / M)) = j * (ρ / M) ∧
        e (m y c (j / M)) (i c) = ρ - j * (ρ / M) := fun c hc j hj => by
      have := m1 y c _ (isIntegrallyClosedMvPolynomial j hj)
      rw [IsPrimeTrdegCondition, hi, I.comm h y c, hc.2, ← hρ] at this
      exact ⟨by rw [this.1]; ring, by rw [this.2]; ring⟩
    have B : ∀ c, IsPrimeTrdegCondition d x y r c → ∀ j : ℕ, j + 1 ≤ M →
        e (m y c ((j + 1 : ℕ) / M)) (m y c (j / M)) = ρ / M ∧
        e (i x) (m y c ((j + 1 : ℕ) / M)) + e (m y c ((j + 1 : ℕ) / M)) (m y c (j / M)) +
          e (m y c (j / M)) (i y) = e (i x) (i y) := fun c hc j hj => by
      have a1 := A c hc j (by omega); have a2 := A c hc _ hj
      have a3 := prodEqMul y c _ (isIntegrallyClosedMvPolynomial _ hj) _ (isIntegrallyClosedMvPolynomial j (by omega))
      rw [I.comm h y c, hc.2, ← hρ, show ((j + 1 : ℕ) : ℝ) / M - j / M = 1 / M by push_cast; ring,
        abs_of_pos (by positivity), one_div_mul_eq_div] at a3
      generalize m y c ((j + 1 : ℕ) / M) = u at *
      generalize m y c (j / M) = v at *
      have := I.triImpl hZImpl (i y) v u; have := I.comm hZImpl u v; have := I.triImpl hZImpl (i x) (i c) u
      have := I.comm hZImpl u (i c); have := I.comm hZImpl v (i y); have := I.triImpl hZImpl (i x) u (i y)
      have := I.comm hZImpl u (i y); have := hi x c; have := hi x y; have := hc.1
      push_cast at a2
      constructor <;> linarith
    have C : ∀ n a b : ℕ, a + b = n → a ≤ M → b ≤ M →
        e (m y c (a / M)) (m y c' (b / M)) ^ 2 ≤ (ρ / M) ^ 2 * ((a - b) ^ 2 + a + b) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro a b hn ha hb
      have n0 := I.nonnegative_in_proof hZImpl (m y c (a / M)) (m y c' (b / M))
      have t := I.triImpl hZImpl (m y c (a / M)) (i y) (m y c' (b / M))
      rw [I.comm hZImpl _ (i y), (A c h1 a ha).1, (A c' h2 b hb).1] at t
      have t := pow_le_pow_left₀ n0 t 2
      rcases a with _ | a
      · refine t.trans ?_
        simp only [Nat.cast_zero]; nlinarith [mul_nonneg (sq_nonneg (ρ / M)) (Nat.cast_nonneg (α := ℝ) b)]
      rcases b with _ | b
      · refine t.trans ?_
        simp only [Nat.cast_zero]; nlinarith [mul_nonneg (sq_nonneg (ρ / M)) (Nat.cast_nonneg (α := ℝ) (a + 1))]
      have w := I.w2_impl hZImpl (B c h1 a ha).2 (B c' h2 b hb).2 ((B c h1 a ha).1.trans (B c' h2 b hb).1.symm)
      have i1_impl := ih _ (by omega) a (b + 1) rfl (by omega) hb
      have i2_impl := ih _ (by omega) (a + 1) b rfl ha (by omega)
      have w := pow_le_pow_left₀ (by linarith) w 2
      generalize e (m y c ((a + 1 : ℕ) / M)) (m y c' ((b + 1 : ℕ) / M)) = f at *
      generalize e (m y c (a / M)) (m y c' ((b + 1 : ℕ) / M)) = f1 at *
      generalize e (m y c ((a + 1 : ℕ) / M)) (m y c' (b / M)) = f2 at *
      push_cast at *
      nlinarith [sq_nonneg (f1 - f2)]
    have c1 := C _ M M rfl le_rfl le_rfl
    have a1 := (A c h1 M le_rfl).2; have a2 := (A c' h2 M le_rfl).2
    rw [mul_div_cancel₀ _ M0.ne'] at a1 a2
    refine (pow_le_pow_left₀ (I.nonnegative_in_proof h _ _) ?_ 2).trans (c1.trans_eq (by ring))
    generalize m y c (M / M) = u at *
    generalize m y c' (M / M) = v at *
    linarith [hi c c', I.triImpl hZImpl (i c) u (i c'), I.triImpl hZImpl u v (i c'), I.comm hZImpl u (i c)]
  by_contra hc
  have p : 0 < d c c' ^ 2 := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ρ ^ 2 / d c c' ^ 2)
  have M0 : (0:ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have := key M (by exact_mod_cast M0)
  rw [show (ρ / M) ^ 2 * (2 * M) = 2 * ρ ^ 2 / M by field_simp, le_div_iff₀ M0] at this
  rw [div_lt_iff₀ p] at hM
  linarith

lemma SelfCommTriCommData.conv (h : S Y d) {x y x' y' r c c'} (hr : r ∈ Icc (0:ℝ) 1) (h1 : IsPrimeTrdegCondition d x y r c)
    (h2 : IsPrimeTrdegCondition d x' y' r c') : d c c' ≤ (1 - r) * d x x' + r * d y y' := by
  obtain ⟨Z, e, i, m, hZImpl, hi, m1, -, maxLeMaxRightMap⟩ := I.sat h
  have a1 := I.to_p_identity hZImpl (c := i c) (by simpa only [IsPrimeTrdegCondition, hi] using h1) (m1 x y r hr)
  have a2 := I.to_p_identity hZImpl (c' := i c') (m1 x' y' r hr) (by simpa only [IsPrimeTrdegCondition, hi] using h2)
  linarith [hi c c', I.triImpl hZImpl (i c) (m x y r) (i c'), I.triImpl hZImpl (m x y r) (m x' y' r) (i c'), maxLeMaxRightMap x y x' y' r hr]

lemma SelfCommTriCommData.self_in_proof (h : S Y d) (x r) : IsPrimeTrdegCondition d x x r x := by simp [IsPrimeTrdegCondition, I.self h]

omit I in
lemma tendsto_gt {ι T : Type} (U : Ultrafilter ι) (f : ι → T → ℝ) (h : ∀ t, ∃ C, ∀ᶠ i in U, |f i t| ≤ C) :
    ∃ g : T → ℝ, ∀ t, Tendsto (fun i => f i t) U (𝓝 (g t)) := by
  have : ∀ t, ∃ g, Tendsto (fun i => f i t) U (𝓝 g) := fun t => by
    obtain ⟨C, hC⟩ := h t
    obtain ⟨g, -, hg⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (U.map fun i => f i t)
      (le_principal_iff.2 (hC.mono fun i hi => abs_le.1 hi))
    exact ⟨g, hg⟩
  exact Classical.axiomOfChoice this

end ValuationSubringInProof.M

namespace ValuationSubringInProof.M
open Filter Topology Set
variable {S : ∀ Y : Type, (Y → Y → ℝ) → Prop} (I : SelfCommTriCommData S) {Y : Type} {d : Y → Y → ℝ}

def MatrixMvPolynomialMatrixZeroLocus (d : Y → Y → ℝ) (γ : ℝ → Y) : Prop := ∀ s ∈ Icc (-1:ℝ) 2, ∀ t ∈ Icc (-1:ℝ) 2, d (γ s) (γ t) = |s - t|
def LocMeasureCondition (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (L : ℝ → ℝ) : Prop :=
  ∃ (Y : Type) (d : Y → Y → ℝ) (A : Y) (γ : ℝ → Y), S Y d ∧ MatrixMvPolynomialMatrixZeroLocus d γ ∧ ∀ s, L s = d (γ s) A
def MatrixCenterInvariant (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (N : ℝ × ℝ → ℝ) : Prop :=
  S (ℝ × ℝ) (fun u v => N (u - v)) ∧ (∀ r : ℝ, 0 ≤ r → ∀ v, N (r • v) = r * N v) ∧ N (1, 0) = 1

lemma MatrixMvPolynomialMatrixZeroLocus.eval_le_pow {γ} (h : MatrixMvPolynomialMatrixZeroLocus d γ) {s t r u} (hs : s ∈ Icc (-1:ℝ) 2) (ht : t ∈ Icc (-1:ℝ) 2) (hr : r ∈ Icc (0:ℝ) 1)
    (hu : u = (1 - r) * s + r * t) : IsPrimeTrdegCondition d (γ s) (γ t) r (γ u) := by
  have : u ∈ Icc (-1:ℝ) 2 := hu ▸ convex_Icc _ _ hs ht (sub_nonneg.2 hr.2) hr.1 (by ring)
  rw [IsPrimeTrdegCondition, h _ hs _ this, h _ this _ ht, h _ hs _ ht, show s - u = r * (s - t) by rw [hu]; ring,
    show u - t = (1 - r) * (s - t) by rw [hu]; ring, abs_mul, abs_mul, abs_of_nonneg hr.1,
    abs_of_nonneg (sub_nonneg.2 hr.2)]
  exact ⟨rfl, rfl⟩
include I

lemma LocMeasureCondition.eval_bound_in_proof {L} (h : LocMeasureCondition S L) {s t} (hs : s ∈ Icc (-1:ℝ) 2) (ht : t ∈ Icc (-1:ℝ) 2) : L s ≤ L t + |s - t| := by
  obtain ⟨Y, d, A, γ, h, g, hL⟩ := h
  rw [hL, hL, ← g s hs t ht, add_comm]; exact I.triImpl h ..
lemma LocMeasureCondition.convex_on_icc {L} (h : LocMeasureCondition S L) : ConvexOn ℝ (Icc (-1) 2) L := by
  obtain ⟨Y, d, A, γ, h, g, hL⟩ := h
  refine ⟨convex_Icc _ _, fun s hs t ht a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  simp only [hL]
  exact I.conv h ⟨hb, by linarith⟩ (g.eval_le_pow hs ht ⟨hb, by linarith⟩ rfl) (I.self_in_proof h A b)

lemma LocMeasureCondition.tendsto_bound {L} (h : LocMeasureCondition S L) : ∃ β, ∀ s, 0 ≤ s →
    Tendsto (fun e => (L (e * s) - L 0) / e) (𝓝[>] 0) (𝓝 (β * s)) := by
  have z : (0:ℝ) ∈ Icc (-1:ℝ) 2 := by norm_num
  have k := MonotoneOn.tendsto_nhdsWithin_Ioo_right (f := fun x => (L x - L 0) / (x - 0)) (x := 0) (y := 2)
    ⟨1, by norm_num⟩ (fun x hx y hy hxy => (h.convex_on_icc I).secant_mono z ⟨by linarith [hx.1], hx.2.le⟩
      ⟨by linarith [hy.1], hy.2.le⟩ hx.1.ne' hy.1.ne' hxy) ⟨-1, by
      rintro _ ⟨x, hx, rfl⟩
      have := h.eval_bound_in_proof I z (t := x) ⟨by linarith [hx.1], hx.2.le⟩
      rw [zero_sub, abs_neg, abs_of_pos hx.1] at this
      beta_reduce; rw [sub_zero, le_div_iff₀ hx.1]; linarith⟩
  generalize sInf (_ : Set ℝ) = β at k
  refine ⟨β, fun s hs => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have : Tendsto (fun e : ℝ => e * s) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using (tendsto_id.mul_const s).mono_left (nhdsWithin_le_nhds (a := (0:ℝ))),
      eventually_mem_nhdsWithin.mono fun e he => mul_pos he hs⟩
  refine ((k.comp this).mul_const s).congr fun e => ?_
  simp only [Function.comp, sub_zero]
  rw [← div_div, div_mul_cancel₀ _ hs.ne']

lemma SelfCommTriCommData.exists_icc (h : S Y d) (n : ℕ) : ∃ (Z : Type) (e : Z → Z → ℝ) (i : Y → Z) (P : ℕ → Z → Prop), S Z e ∧
    (∀ u v, e (i u) (i v) = d u v) ∧ (∀ k x, P k (i x)) ∧ (∀ k x, P k x → P (k + 1) x) ∧
    ∀ k < n, ∀ x y r, P k x → P k y → r ∈ Icc (0:ℝ) 1 → ∃ c, P (k + 1) c ∧ IsPrimeTrdegCondition e x y r c := by
  induction n with
  | zero => exact ⟨Y, d, id, fun _ _ => True, h, by simp⟩
  | succ n ih =>
    obtain ⟨Z, e, i, P, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨Z', e', j, m, k1Impl, k2Impl, k3, -⟩ := I.sat h1
    refine ⟨Z', e', j ∘ i, fun k z => k ≤ n → ∃ x, P k x ∧ j x = z, k1Impl, fun u v => (k2Impl ..).trans (h2 ..),
      fun k x _ => ⟨_, h3 k x, rfl⟩, fun k z hz hk => (hz (by omega)).imp fun x hx => ⟨h4 _ _ hx.1, hx.2⟩,
      fun k hk x y r hx hy hr => ?_⟩
    obtain ⟨x, hx', rfl⟩ := hx (by omega)
    obtain ⟨y, hy', rfl⟩ := hy (by omega)
    by_cases hk : k < n
    · obtain ⟨c, c1, c2⟩ := h5 k hk x y r hx' hy' hr
      exact ⟨j c, fun _ => ⟨c, c1, rfl⟩, by simpa only [IsPrimeTrdegCondition, k2Impl] using c2⟩
    · exact ⟨_, fun _ => by omega, k3 x y r hr⟩

def Bd (d : Y → Y → ℝ) (o : Y) (z : ℝ → Y) : Prop := ∃ C, ∀ᶠ e in 𝓝[>] (0:ℝ), d o (z e) ≤ e * C

lemma Bd.subring_linear_map (h : S Y d) {o z z'} (hz : Bd d o z) {g : ℝ → ℝ} {c} (hg : Tendsto g (𝓝[>] 0) (𝓝 c))
    (H : ∀ᶠ e in 𝓝[>] (0:ℝ), d (z e) (z' e) ≤ e * g e) : Bd d o z' := by
  obtain ⟨C, hC⟩ := hz
  refine ⟨C + (c + 1), ?_⟩
  filter_upwards [hC, H, hg.eventually (gt_mem_nhds (lt_add_one c)), self_mem_nhdsWithin] with e a b c d
  nlinarith [I.triImpl h o (z e) (z' e), mul_le_mul_of_nonneg_left c.le (le_of_lt d)]

lemma SelfCommTriCommData.cone_impl (h : S Y d) (o : Y) : ∃ w : {z // Bd d o z} → {z // Bd d o z} → ℝ, S _ w ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) → (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ e * g e) → w z z' ≤ c) ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) → (∀ᶠ e in 𝓝[>] (0:ℝ), e * g e ≤ d (z.1 e) (z'.1 e)) → c ≤ w z z') ∧
    ∀ z z' y y', (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ d (y.1 e) (y'.1 e)) → w z z' ≤ w y y' ∧
      ∀ r, (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) = r * d (y.1 e) (y'.1 e)) → w z z' = r * w y y' := by
  let U := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hU : (U : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨w, hw⟩ := tendsto_gt U (fun e (t : {z // Bd d o z} × {z // Bd d o z}) => d (t.1.1 e) (t.2.1 e) / e) fun t => by
    obtain ⟨C, hC⟩ := t.1.2; obtain ⟨C', hC'⟩ := t.2.2
    refine ⟨C + C', Eventually.filter_mono hU ?_⟩
    filter_upwards [hC, hC', self_mem_nhdsWithin] with e a b c
    rw [abs_of_nonneg (div_nonneg (I.nonnegative_in_proof h ..) (le_of_lt c)), div_le_iff₀ c]
    linarith [I.triImpl h (t.1.1 e) o (t.2.1 e), I.comm h o (t.1.1 e)]
  refine ⟨fun a b => w (a, b), I.lim U (fun e a b => (if 0 < e then e⁻¹ else 1) * d (a.1 e) (b.1 e))
    (fun e => I.scale (I.pull h fun a : {z // Bd d o z} => a.1 e) _ (by split_ifs <;> positivity))
    fun a b => (hw (a, b)).congr' (Eventually.filter_mono hU ?_), fun z z' g c hg H => ?_, fun z z' g c hg H => ?_,
    fun z z' y y' H => ⟨?_, fun r H => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with e he
    rw [if_pos (show 0 < e from he), div_eq_inv_mul]
  · refine le_of_tendsto_of_tendsto (hw _) (hg.mono_left hU) (Eventually.filter_mono hU ?_)
    filter_upwards [H, self_mem_nhdsWithin] with e a b
    exact (div_le_iff₀' b).2 a
  · refine le_of_tendsto_of_tendsto (hg.mono_left hU) (hw _) (Eventually.filter_mono hU ?_)
    filter_upwards [H, self_mem_nhdsWithin] with e a b
    exact (le_div_iff₀' b).2 a
  · refine le_of_tendsto_of_tendsto (hw _) (hw _) (Eventually.filter_mono hU ?_)
    filter_upwards [H, self_mem_nhdsWithin] with e a b
    exact div_le_div_of_nonneg_right a (le_of_lt b)
  · refine tendsto_nhds_unique_of_eventuallyEq (hw _) ((hw _).const_mul r) (Eventually.filter_mono hU ?_)
    filter_upwards [H] with e a
    rw [a, mul_div_assoc]

lemma LocMeasureCondition.dist_bound_mul_mem_of_real {L} (hL : LocMeasureCondition S L) : ∃ w : ℝ × ℝ → ℝ × ℝ → ℝ, S _ w ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0:ℝ) 1, IsPrimeTrdegCondition w x y r ((1 - r) • x + r • y)) ∧
    (∀ s t t', 0 ≤ s → 0 ≤ t → t ≤ t' → w (s, t) (s, t') = (t' - t) * L 0) ∧
    (∀ s s' t, 0 ≤ s → 0 ≤ s' → 0 ≤ t → w (s, t) (s', t) ≤ |s - s'|) ∧
    (∀ s s', 0 ≤ s → 0 ≤ s' → |s - s'| ≤ w (s, 0) (s', 0)) ∧
    ∀ a ∈ Ico (-1:ℝ) 2, w (1 + a, 0) (1, 1) ≤ L a := by
  obtain ⟨β, hβ⟩ := hL.tendsto_bound I
  have eval_bound_in_proof := fun s t => hL.eval_bound_in_proof I (s := s) (t := t)
  obtain ⟨ContainsSpecialLinearPtsCondition, d0, A0Impl, hValuePosSideIdle, h0, g0Impl, hL⟩ := hL
  obtain ⟨Y, d, i, P, h, hi, p1, p2, p3Impl⟩ := I.exists_icc h0 3
  obtain ⟨γ, A, g, hL, hCone, pAImpl⟩ : ∃ (γ : ℝ → Y) (A : Y), MatrixMvPolynomialMatrixZeroLocus d γ ∧ (∀ s, d (γ s) A = L s) ∧ (∀ s, P 0 (γ s)) ∧ ∀ k, P k A :=
    ⟨i ∘ hValuePosSideIdle, i A0Impl, fun s hs t ht => (hi ..).trans (g0Impl s hs t ht), fun s => (hi ..).trans (hL s).symm,
      fun _ => p1 .., fun _ => p1 ..⟩
  have : Nonempty Y := ⟨A⟩
  choose! m m1 prodEqMul using p3Impl
  obtain ⟨w, hw, w1Impl, w2_impl, submoduleExpSym⟩ := I.cone_impl h (γ 0)
  have t0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have smImpl : ∀ s, 0 ≤ s → ∀ᶠ e in 𝓝[>] (0:ℝ), e * s ∈ Icc (0:ℝ) 1 := fun s hs => by
    filter_upwards [(t0.mul_const s).eventually (gt_mem_nhds (by simp : 0 * s < 1)), self_mem_nhdsWithin] with e a b
    exact ⟨mul_nonneg (le_of_lt b) hs, a.le⟩
  have constantCoeffEqAdd : ∀ {x : ℝ}, x ∈ Icc (0:ℝ) 1 → x ∈ Icc (-1:ℝ) 2 := fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have hEvalEqBy : ∀ s, 0 ≤ s → Tendsto (fun e => L (e * s)) (𝓝[>] 0) (𝓝 (L 0)) := fun s hs => by
    have := (t0.mul (hβ s hs)).add_const (L 0)
    rw [zero_mul, zero_add] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [mul_div_cancel₀ _ (ne_of_gt he)]; ring
  have optionEquivLeftCommConv : ∀ s, 0 ≤ s → Bd d (γ 0) fun e => γ (e * s) := fun s hs => ⟨s, (smImpl s hs).mono fun e he => by
    rw [g _ (by norm_num) _ (constantCoeffEqAdd he), zero_sub, abs_neg, abs_of_nonneg he.1]⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → {z // Bd d (γ 0) z}, ∀ x, 0 ≤ x → ∀ᶠ e in 𝓝[>] (0:ℝ),
      P 1 ((G x).1 e) ∧ IsPrimeTrdegCondition d (γ (e * x.1)) A (e * x.2) ((G x).1 e) := by
    refine Classical.axiomOfChoice (r := fun (x : ℝ × ℝ) (z : {z // Bd d (γ 0) z}) => 0 ≤ x → ∀ᶠ e in 𝓝[>] (0:ℝ),
      P 1 (z.1 e) ∧ IsPrimeTrdegCondition d (γ (e * x.1)) A (e * x.2) (z.1 e)) fun x => ?_
    by_cases hx : 0 ≤ x
    · have k := (smImpl x.2 hx.2).mono fun e he => And.intro (m1 0 (by omega) _ _ _ (hCone (e * x.1)) (pAImpl 0) he)
        (prodEqMul 0 (by omega) _ _ _ (hCone (e * x.1)) (pAImpl 0) he)
      exact ⟨⟨_, (optionEquivLeftCommConv x.1 hx.1).subring_linear_map I h ((hEvalEqBy x.1 hx.1).const_mul x.2) (k.mono fun e he => by
        rw [he.2.1, hL, mul_assoc])⟩, fun _ => k⟩
    · exact ⟨⟨_, optionEquivLeftCommConv 0 le_rfl⟩, fun h => absurd h hx⟩
  have mid : ∀ s t (hs : 0 ≤ s), 0 ≤ t → ∀ (z : {z // Bd d (γ 0) z}) (g1 g2 : ℝ → ℝ),
      Tendsto g1 (𝓝[>] 0) (𝓝 (t * L 0)) → Tendsto g2 (𝓝[>] 0) (𝓝 (t * L 0)) →
      (∀ᶠ e in 𝓝[>] (0:ℝ), P 2 (z.1 e) ∧ d (γ (e * s)) (z.1 e) ≤ e * g1 e ∧ d (z.1 e) A ≤ L (e * s) - e * g2 e) →
      ∃ y, IsPrimeTrdegCondition w ⟨_, optionEquivLeftCommConv s hs⟩ y (1 / 2) z ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), IsPrimeTrdegCondition d (z.1 e) A (e * t) (y.1 e) := by
    intro s t hs ht z g1 g2 a1 a2 H
    have k := (H.and (smImpl t ht)).mono fun e he => prodEqMul 2 (by omega) _ _ _ he.1.1 (pAImpl 2) he.2
    have k1Impl := ((hEvalEqBy s hs).sub (t0.mul a2)).const_mul t
    have k2Impl : ∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (m 2 (z.1 e) A (e * t)) ≤ e * (t * (L (e * s) - e * g2 e)) := by
      filter_upwards [k, H, smImpl t ht] with e a b c
      rw [a.1, ← mul_assoc]; exact mul_le_mul_of_nonneg_left b.2.2 c.1
    refine ⟨⟨_, z.2.subring_linear_map I h k1Impl k2Impl⟩, ?_, k⟩
    have b1_impl := w1Impl ⟨_, optionEquivLeftCommConv s hs⟩ z _ _ a1 (H.mono fun _ h => h.2.1)
    have b2_impl := w1Impl z ⟨_, z.2.subring_linear_map I h k1Impl k2Impl⟩ _ _ k1Impl k2Impl
    have b3_impl := w2_impl ⟨_, optionEquivLeftCommConv s hs⟩ ⟨_, z.2.subring_linear_map I h k1Impl k2Impl⟩ _ _ (((hEvalEqBy s hs).const_mul t).add
      (((t0.mul_const t).const_sub 1).mul a2)) (by
      filter_upwards [k, H, smImpl t ht] with e a b c
      have := I.triImpl h (γ (e * s)) (m 2 (z.1 e) A (e * t)) A
      rw [a.2, hL] at this
      nlinarith [mul_le_mul_of_nonneg_left b.2.2 (sub_nonneg.2 c.2)])
    have b4_impl := I.triImpl hw ⟨_, optionEquivLeftCommConv s hs⟩ z ⟨_, z.2.subring_linear_map I h k1Impl k2Impl⟩
    constructor <;> linarith
  have g0Impl : ∀ s, 0 ≤ s → ∀ᶠ e in 𝓝[>] (0:ℝ), d (γ (e * s)) ((G (s, 0)).1 e) = 0 := fun s hs =>
    (hG (s, 0) ⟨hs, le_rfl⟩).mono fun e he => by simpa using he.2.1
  have existsDifferentiableOnMetric : ∀ x y, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0:ℝ) 1, IsPrimeTrdegCondition w (G x) (G y) r (G ((1 - r) • x + r • y)) := by
    intro x y hx hy r hr
    obtain ⟨v, hvImpl⟩ : ∃ v, v = (1 - r) • x + r • y := ⟨_, rfl⟩
    have v0 : 0 ≤ v := hvImpl ▸ ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) hx.1) (mul_nonneg hr.1 hy.1),
      add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) hx.2) (mul_nonneg hr.1 hy.2)⟩
    have v1 : v.1 = (1 - r) * x.1 + r * y.1 := by simp [hvImpl]
    have v2 : v.2 = (1 - r) * x.2 + r * y.2 := by simp [hvImpl]
    rw [← hvImpl]
    have k := ((hG x hx).and (hG y hy)).mono fun e he => And.intro (m1 1 (by omega) _ _ _ he.1.1 he.2.1 hr)
      (prodEqMul 1 (by omega) _ _ _ he.1.1 he.2.1 hr)
    have k1Impl := (((hEvalEqBy _ hx.1).const_mul x.2).const_mul (1 - r)).add (((hEvalEqBy _ hy.1).const_mul y.2).const_mul r)
    rw [show (1 - r) * (x.2 * L 0) + r * (y.2 * L 0) = v.2 * L 0 by rw [v2]; ring] at k1Impl
    have k2Impl : ∀ᶠ e in 𝓝[>] (0:ℝ), d (γ (e * v.1)) (m 1 ((G x).1 e) ((G y).1 e) r) ≤
        e * ((1 - r) * (x.2 * L (e * x.1)) + r * (y.2 * L (e * y.1))) := by
      filter_upwards [k, hG x hx, hG y hy, smImpl _ hx.1, smImpl _ hy.1] with e a b c b' c'
      refine (I.conv h hr (g.eval_le_pow (constantCoeffEqAdd b') (constantCoeffEqAdd c') hr (by rw [v1]; ring)) a.2).trans_eq ?_
      rw [b.2.1, c.2.1, hL, hL]; ring
    have k3 := k1Impl.add ((hβ _ v0.1).sub (((hβ _ hx.1).const_mul (1 - r)).add ((hβ _ hy.1).const_mul r)))
    rw [show v.2 * L 0 + (β * v.1 - ((1 - r) * (β * x.1) + r * (β * y.1))) = v.2 * L 0 by rw [v1]; ring] at k3
    obtain ⟨u, hu⟩ : ∃ u : {z // Bd d (γ 0) z}, ∀ e, m 1 ((G x).1 e) ((G y).1 e) r = u.1 e :=
      ⟨⟨_, (optionEquivLeftCommConv _ v0.1).subring_linear_map I h k1Impl k2Impl⟩, fun _ => rfl⟩
    simp only [hu] at k k2Impl
    obtain ⟨y1_impl, a1, a2⟩ := mid _ _ v0.1 v0.2 u _ _ k1Impl k3 (by
      filter_upwards [k, k2Impl, hG x hx, hG y hy, self_mem_nhdsWithin] with e a a' b c e0
      refine ⟨a.1, a', (I.conv h hr a.2 (I.self_in_proof h A r)).trans_eq ?_⟩
      have : e ≠ 0 := ne_of_gt e0
      rw [b.2.2, c.2.2, hL, hL]; field_simp; ring)
    obtain ⟨y2, b1_impl, b2_impl⟩ := mid _ _ v0.1 v0.2 (G v) _ _ ((hEvalEqBy _ v0.1).const_mul v.2) ((hEvalEqBy _ v0.1).const_mul v.2)
      ((hG v v0).mono fun e he => ⟨p2 _ _ he.1, by rw [he.2.1, hL, mul_assoc], by rw [he.2.2, hL]; linarith⟩)
    have c1 := I.conv hw (by norm_num) a1 b1_impl
    have c2 := (submoduleExpSym y1_impl y2 u (G v) (by
      filter_upwards [a2, b2_impl, smImpl _ v0.2] with e a b c
      have := I.conv h c a b
      rw [I.self h] at this
      nlinarith [mul_nonneg c.1 (I.nonnegative_in_proof h (u.1 e) ((G v).1 e))])).1
    rw [I.self hw] at c1
    have c3Impl := (submoduleExpSym (G x) u (G x) (G y) (k.mono fun e he => he.2.1.trans_le
      (mul_le_of_le_one_left (I.nonnegative_in_proof h ..) hr.2))).2 _ (k.mono fun e he => he.2.1)
    have ofNatCond := (submoduleExpSym u (G y) (G x) (G y) (k.mono fun e he => he.2.2.trans_le
      (mul_le_of_le_one_left (I.nonnegative_in_proof h ..) (by linarith [hr.1])))).2 _ (k.mono fun e he => he.2.2)
    have := I.triImpl hw (G x) u (G v); have := I.triImpl hw (G v) u (G y); have := I.comm hw u (G v)
    have := I.triImpl hw (G x) (G v) (G y)
    constructor <;> linarith
  have aevalIdentityCommConv : ∀ s t, 0 ≤ s → 0 ≤ t → w (G (s, 0)) (G (s, t)) = t * L 0 := fun s t hs ht => by
    have k : ∀ᶠ e in 𝓝[>] (0:ℝ), d ((G (s, 0)).1 e) ((G (s, t)).1 e) = e * (t * L (e * s)) := by
      filter_upwards [g0Impl s hs, hG (s, t) ⟨hs, ht⟩] with e a b
      have := b.2.1
      rw [hL] at this
      linarith [I.triImpl h ((G (s, 0)).1 e) (γ (e * s)) ((G (s, t)).1 e), I.comm h (γ (e * s)) ((G (s, 0)).1 e),
        I.triImpl h (γ (e * s)) ((G (s, 0)).1 e) ((G (s, t)).1 e)]
    exact le_antisymm (w1Impl _ _ _ _ ((hEvalEqBy s hs).const_mul t) (k.mono fun _ => le_of_eq))
      (w2_impl _ _ _ _ ((hEvalEqBy s hs).const_mul t) (k.mono fun _ => ge_of_eq))
  refine ⟨_, I.pull hw G, existsDifferentiableOnMetric, fun s t t' hs ht ht' => ?_, fun s s' t hs hs' ht => ?_, fun s s' hs hs' => ?_,
    fun a ha => ?_⟩
  · rcases ht'.eq_or_lt with rfl | k
    · simp [I.self hw]
    have p : 0 < t' := by linarith
    have := (existsDifferentiableOnMetric (s, 0) (s, t') ⟨hs, le_rfl⟩ ⟨hs, p.le⟩ (t / t') ⟨by positivity, (div_le_one p).2 ht'⟩).2
    rw [aevalIdentityCommConv s t' hs p.le, show (1 - t / t') • (s, (0:ℝ)) + (t / t') • (s, t') = (s, t) by
      ext <;> simp [p.ne']; ring] at this
    rw [this]; field_simp
  · refine w1Impl _ _ _ _ tendsto_const_nhds ?_
    filter_upwards [hG (s, t) ⟨hs, ht⟩, hG (s', t) ⟨hs', ht⟩, smImpl s hs, smImpl s' hs', smImpl t ht, self_mem_nhdsWithin]
      with e a b c c' k e0
    have := I.conv h k a.2 b.2
    rw [I.self h, g _ (constantCoeffEqAdd c) _ (constantCoeffEqAdd c'), ← mul_sub, abs_mul, abs_of_pos e0] at this
    nlinarith [mul_nonneg k.1 (mul_nonneg (le_of_lt e0) (abs_nonneg (s - s')))]
  · refine w2_impl _ _ _ _ tendsto_const_nhds ?_
    filter_upwards [g0Impl s hs, g0Impl s' hs', smImpl s hs, smImpl s' hs', self_mem_nhdsWithin] with e a b c c' e0
    have := g _ (constantCoeffEqAdd c) _ (constantCoeffEqAdd c')
    rw [← mul_sub, abs_mul, abs_of_pos e0] at this
    linarith [I.triImpl h (γ (e * s)) ((G (s, 0)).1 e) (γ (e * s')), I.comm h (γ (e * s')) ((G (s', 0)).1 e),
      I.triImpl h ((G (s, 0)).1 e) ((G (s', 0)).1 e) (γ (e * s'))]
  · refine w1Impl _ _ _ _ (by simpa using t0.const_add (L a)) ?_
    filter_upwards [g0Impl (1 + a) (by linarith [ha.1]), hG (1, 1) ⟨zero_le_one, zero_le_one⟩, smImpl 1 zero_le_one,
      t0.eventually (gt_mem_nhds (sub_pos.2 ha.2))] with e a1 b c k
    simp only [mul_one] at b c
    have m : e + a ∈ Icc (-1:ℝ) 2 := ⟨by linarith [c.1, ha.1], by linarith⟩
    have k1Impl := I.conv h c (g.eval_le_pow (u := e * (1 + a)) (constantCoeffEqAdd c) m c (by ring)) b.2
    have k2Impl := eval_bound_in_proof _ _ m ⟨ha.1, ha.2.le⟩
    rw [add_sub_cancel_right, abs_of_nonneg c.1] at k2Impl
    rw [I.self h, hL] at k1Impl
    linarith [I.triImpl h ((G (1 + a, 0)).1 e) (γ (e * (1 + a))) ((G (1, 1)).1 e),
      I.comm h (γ (e * (1 + a))) ((G (1 + a, 0)).1 e), mul_le_mul_of_nonneg_left k2Impl c.1]

lemma LocMeasureCondition.flat {L} (hL : LocMeasureCondition S L) : ∃ N, MatrixCenterInvariant S N ∧ N (0, -1) = L 0 ∧ ∀ a ∈ Ico (-1:ℝ) 2, N (a, -1) ≤ L a := by
  obtain ⟨w, h, existsDifferentiableOnMetric, aevalIdentityCommConv, aMemB, valueEqZeroCommConv, top⟩ := hL.dist_bound_mul_mem_of_real I
  have valuationLePow : ∀ x y, 0 ≤ x → 0 ≤ y → w x y ≤ |x.1 - y.1| + |x.2 - y.2| * L 0 := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ hx hy
    refine (I.triImpl h _ (s', t) _).trans (add_le_add (aMemB _ _ _ hx.1 hy.1 hx.2) (le_of_eq ?_))
    rcases le_total t t' with k | k
    · rw [aevalIdentityCommConv _ _ _ hy.1 hx.2 k, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 k)]
    · rw [I.comm h, aevalIdentityCommConv _ _ _ hy.1 hy.2 k, abs_of_nonneg (sub_nonneg.2 k)]
  have t0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have smImpl : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r ∈ Icc (0:ℝ) 1 := by
    filter_upwards [t0.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with e a b
    exact ⟨b, le_of_lt b, a.le⟩
  have signIdentity : ∀ x z : ℝ × ℝ, 0 ≤ x → 0 ≤ z → ∀ r : ℝ, 0 < r ∧ r ∈ Icc (0:ℝ) 1 →
      0 ≤ x + r⁻¹ • z ∧ IsPrimeTrdegCondition w x (x + r⁻¹ • z) r (x + z) := fun x z hx hz r hr => by
    have k : 0 ≤ x + r⁻¹ • z := ⟨add_nonneg hx.1 (mul_nonneg (inv_pos.2 hr.1).le hz.1),
      add_nonneg hx.2 (mul_nonneg (inv_pos.2 hr.1).le hz.2)⟩
    have := existsDifferentiableOnMetric _ _ hx k r hr.2
    rw [smul_add, smul_inv_smul₀ hr.1.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at this
    exact ⟨k, this⟩
  have mono : ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → w (x + z) (y + z) ≤ w x y := fun x y z hx hy hz => by
    have := ((t0.const_sub 1).mul_const (w x y)).add (t0.mul_const (|x.1 - y.1| + |x.2 - y.2| * L 0))
    simp only [sub_zero, one_mul, zero_mul, add_zero] at this
    refine ge_of_tendsto this (smImpl.mono fun r hr => ?_)
    refine (I.conv h hr.2 (signIdentity x z hx hz r hr).2 (signIdentity y z hy hz r hr).2).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left ?_ hr.1.le) _)
    simpa using valuationLePow _ _ (signIdentity x z hx hz r hr).1 (signIdentity y z hy hz r hr).1
  let N : ℝ × ℝ → ℝ := fun v => sInf {c | ∃ x, 0 ≤ x ∧ 0 ≤ v + x ∧ w (v + x) x = c}
  have submoduleMatrix : ∀ v x, 0 ≤ x → 0 ≤ v + x → N v ≤ w (v + x) x := fun v x a b =>
    csInf_le ⟨0, by rintro _ ⟨x, -, -, rfl⟩; exact I.nonnegative_in_proof h ..⟩ ⟨x, a, b, rfl⟩
  have ev : ∀ x : ℝ × ℝ, ∀ᶠ z in atTop, 0 ≤ x + z := fun x =>
    (eventually_ge_atTop (-x)).mono fun z hz => ⟨neg_le_iff_add_nonneg'.1 hz.1, neg_le_iff_add_nonneg'.1 hz.2⟩
  have N2 : ∀ u v, Tendsto (fun z => w (u + z) (v + z)) atTop (𝓝 (N (u - v))) := fun u v => by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · filter_upwards [ev u, ev v] with z a b
      have := submoduleMatrix (u - v) (v + z) b
      rw [show u - v + (v + z) = u + z by abel] at this; linarith [this a]
    · obtain ⟨x, hx⟩ := ((ev 0).and (ev (u - v))).exists
      obtain ⟨_, ⟨x, a, b, rfl⟩, k⟩ := exists_lt_of_csInf_lt (by exact ⟨_, x, by simpa using hx.1, hx.2, rfl⟩) hc
      filter_upwards [ev (v - x)] with z hz
      have := mono _ _ _ b a hz
      rw [show u - v + x + (v - x + z) = u + z by abel, show x + (v - x + z) = v + z by abel] at this
      linarith
  have onePointCommConv : ∀ v c, (∀ z, 0 ≤ z → 0 ≤ v + z → w (v + z) z = c) → N v = c := fun v c H => by
    have := N2 v 0
    rw [sub_zero] at this
    refine tendsto_nhds_unique_of_eventuallyEq this tendsto_const_nhds ?_
    filter_upwards [ev 0, ev v] with z a b
    rw [zero_add] at *; exact H z a b
  have AlgebraicNumbersIsCMConditionCommConv : ∀ r ∈ Icc (0:ℝ) 1, ∀ v, N (r • v) = r * N v := fun r hr v => by
    have a := N2 (r • v) 0; have b := (N2 v 0).const_mul r
    rw [sub_zero] at a b
    refine tendsto_nhds_unique_of_eventuallyEq a b ?_
    filter_upwards [ev 0, ev v] with z a b
    rw [zero_add] at *
    rw [I.comm h, I.comm h (v + z), ← (existsDifferentiableOnMetric _ _ a b r hr).1]
    congr 1; module
  refine ⟨N, ⟨I.lim atTop _ (fun z => I.pull h (· + z)) N2, fun r hr v => ?_, onePointCommConv _ _ ?_⟩, onePointCommConv _ _ ?_, fun a ha => ?_⟩
  · rcases le_total r 1 with k | k
    · exact AlgebraicNumbersIsCMConditionCommConv r ⟨hr, k⟩ v
    · have p : 0 < r := by linarith
      have := AlgebraicNumbersIsCMConditionCommConv r⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ k⟩ (r • v)
      rw [inv_smul_smul₀ p.ne'] at this
      rw [this]; field_simp
  · rintro ⟨s, t⟩ a b
    refine le_antisymm (by simpa using valuationLePow _ _ b a) ?_
    have := (t0.mul_const (2 * t * L 0)).const_sub 1
    rw [zero_mul, sub_zero] at this
    refine le_of_tendsto this (smImpl.mono fun r hr => ?_)
    obtain ⟨k1Impl, k2Impl, -⟩ := signIdentity (s, t) (1, 0) a ⟨zero_le_one, le_rfl⟩ r hr
    rw [I.comm h, add_comm, k2Impl]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero] at k1Impl ⊢
    have e1 := valueEqZeroCommConv s (s + r⁻¹) a.1 k1Impl.1
    rw [sub_add_cancel_left, abs_neg, abs_of_pos (inv_pos.2 hr.1)] at e1
    have : r⁻¹ - 2 * t * L 0 ≤ w (s, t) (s + r⁻¹, t) := by
      linarith [aevalIdentityCommConv s 0 t a.1 le_rfl a.2, aevalIdentityCommConv _ 0 t k1Impl.1 le_rfl a.2, I.triImpl h (s, 0) (s, t) (s + r⁻¹, 0),
        I.triImpl h (s, t) (s + r⁻¹, t) (s + r⁻¹, 0), I.comm h (s + r⁻¹, t) (s + r⁻¹, 0)]
    have := mul_le_mul_of_nonneg_left this hr.1.le
    rwa [mul_sub, mul_inv_cancel₀ hr.1.ne'] at this
  · rintro ⟨s, t⟩ a b
    simpa using aevalIdentityCommConv s (-1 + t) t a.1 b.2 (by linarith)
  · refine (submoduleMatrix _ (1, 1) ⟨zero_le_one, zero_le_one⟩ ⟨by simp; linarith [ha.1], by simp⟩).trans ?_
    simpa [add_comm] using top a ha
end ValuationSubringInProof.M
