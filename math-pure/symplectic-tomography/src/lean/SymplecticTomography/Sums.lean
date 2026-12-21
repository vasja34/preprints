import SymplecticTomography.Original

/-! A second bearing separates the two lengths in each marked pair. -/
noncomputable section
open Matrix Set Real

namespace SymplecticTomography

def ratio (c b : ℝ) := sin (arccos b) / sin (arccos c - arccos b)

theorem triangle {x y z c b : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hc : c ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1)
    (hd : b * z = x + c * y) (he : z ^ 2 = x ^ 2 + y ^ 2 + 2 * (c * (x * y))) :
    0 < sin (arccos c - arccos b) ∧ ratio c b = y / x := by
  have hs : 0 < sin (arccos c) := by
    rw [sin_arccos]
    exact sqrt_pos.mpr (by nlinarith [hc.1, hc.2])
  have h₁ : sin (arccos b) * z = sin (arccos c) * y := by
    rw [sin_arccos, sin_arccos]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, sq_sqrt (by nlinarith [hb.1, hb.2]), sq_sqrt (by nlinarith [hc.1, hc.2])]
    linear_combination he - congrArg (fun t : ℝ => t ^ 2) hd
  have h₂ : sin (arccos c - arccos b) * z = sin (arccos c) * x := by
    rw [sin_sub, cos_arccos hb.1 hb.2, cos_arccos hc.1.le hc.2.le]
    linear_combination sin (arccos c) * hd - c * h₁
  have hp := pos_of_mul_pos_left (h₂.symm ▸ mul_pos hs hx : 0 < sin (arccos c - arccos b) * z) hz.le
  refine ⟨hp, (div_eq_div_iff hp.ne' hx.ne').mpr (mul_right_cancel₀ hz.ne' ?_)⟩
  linear_combination x * h₁ - y * h₂

section Bearings
variable {α : Type} [Fintype α] [DecidableEq α] {A : Sq α}

omit [Fintype α] in
theorem sum_ne {i j : α} (hij : i ≠ j) : axis i + axis j ≠ 0 := by
  intro he
  have h := congrFun he j
  simp [axis, Ne.symm hij] at h

omit [DecidableEq α] in
theorem dot_corr (ha : A.PosDef) {x y : Vec α} (hx : x ≠ 0) (hy : y ≠ 0) :
    corr x y A * (lengthOf A x * lengthOf A y) = pair A x y :=
  div_mul_cancel₀ _ (mul_pos (length_pos ha hx) (length_pos ha hy)).ne'

theorem ratio_eq (ha : A.PosDef) {i j : α} (hij : i ≠ j) :
    ratio (corr (axis i) (axis j) A) (corr (axis i) (axis i + axis j) A) =
      √(A j j) / √(A i i) := by
  have hx := length_pos ha (axis_ne i)
  have hy := length_pos ha (axis_ne j)
  have hz := length_pos ha (sum_ne hij)
  have ht := triangle hx hy hz (axis_corr_strict ha hij)
    (corr_mem ha (axis_ne i) (sum_ne hij))
  have hd : corr (axis i) (axis i + axis j) A * lengthOf A (axis i + axis j) =
      lengthOf A (axis i) + corr (axis i) (axis j) A * lengthOf A (axis j) := by
    apply mul_left_cancel₀ hx.ne'
    rw [mul_left_comm, dot_corr ha (axis_ne _) (sum_ne hij), pair_add_r, mul_add,
      ← sq, length_sq ha, mul_left_comm (lengthOf _ _), dot_corr ha (axis_ne _) (axis_ne _)]
    rfl
  specialize ht hd (by rw [length_sq ha, length_sq ha, length_sq ha,
    energy_add (symmetric ha), dot_corr ha (axis_ne _) (axis_ne _)])
  simpa only [lengthOf, energy_axis] using ht.2

end Bearings

variable {ι : Type} [Fintype ι] [LinearOrder ι] {G H : Form ι}

theorem recover_diagonal (hg : G ∈ model ι) (i : ι) :
    √(normalized G (.inr i) (.inr i)) /
      ratio (corr (axis (.inl i)) (axis (.inr i)) G)
        (corr (axis (.inl i)) (axis (.inl i) + axis (.inr i)) G) = G (.inl i) (.inl i) := by
  have hx : 0 < G (.inl i) (.inl i) := hg.1.diag_pos
  have hy : 0 < G (.inr i) (.inr i) := hg.1.diag_pos
  rw [ratio_eq hg.1 (by simp), normalized, stretch_length (normalize_pos hg),
    factors, Sum.elim_inr, normalizeBy, inv_inv]
  field_simp
  exact sq_sqrt hx.le

namespace WithSums

abbrev Name (α : Type) := α ⊕ (α × α)
abbrev Query (α : Type) := Name α × Name α
def label {α : Type} [DecidableEq α] : Name α → Vec α :=
  Sum.elim axis (fun a => axis a.1 + axis a.2)

def observe {α : Type} [DecidableEq α] [Fintype α] (a : Query α) :=
  overlap (label a.1) (label a.2)

def includeAxes (p : Original.Query ι) : Query (Phase ι) := (.inl p.1, .inl p.2)
def extra (i : ι) : Query (Phase ι) := (.inl (.inl i), .inr (.inl i, .inr i))

def design (ι : Type) [LinearOrder ι] [Fintype ι] : List (Query (Phase ι)) :=
  (Original.design ι).map includeAxes ++ schedule extra

theorem design_length : (design ι).length = budget ι := by
  rw [design, List.length_append, List.length_map, Original.design_length, schedule_length,
    count_split, add_comm]

theorem fixed : Fixed observe id (model ι) (design ι) := by
  intro G hg H hh he
  have hm := Original.measured (G := G) (H := H) fun q hq =>
    he _ (List.mem_append_left _ (List.mem_map_of_mem hq))
  have hn := normalized_eq hg hh hm
  refine mixed_unique hg hh (fun i => ?_) hm
  have hc := (overlap_eq hg.1 hh.1 (axis_ne _) (axis_ne _)).mp (hm.2 i i le_rfl)
  have hb := (overlap_eq hg.1 hh.1 (axis_ne (Sum.inl i : Phase ι))
    (sum_ne (show Sum.inl i ≠ Sum.inr i by simp))).mp
      (he _ (List.mem_append_right _ (in_schedule extra i)))
  exact (recover_diagonal hg i).symm.trans (by rw [hn, hc, hb, recover_diagonal hh]; rfl)

end WithSums

theorem sum_optimal [Nonempty ι] (n : ℕ) :
    Solves WithSums.observe id n (model ι) ↔ budget ι ≤ n := by
  constructor
  · intro h
    apply rank_lower
    exact h.simulate fun q =>
      ⟨.meet (WithSums.label q.1) (WithSums.label q.2), fun _ _ _ _ he => he⟩
  · intro hn
    apply (WithSums.fixed (ι := ι)).solves.extend
    rwa [WithSums.design_length]

end SymplecticTomography
