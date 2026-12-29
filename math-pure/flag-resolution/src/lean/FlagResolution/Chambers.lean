module

public import FlagResolution.Letters

/-! # The sign conditions that keep every branch affine -/

@[expose] public section
noncomputable section
namespace FlagResolution.Cells
open Set Filter Topology

variable {ι : Type} {p x y : Vec ι}

def chamber (p : Vec ι) : Set (Vec ι) := {x | ∀ q : Form ι,
  (0 ≤ level q p → 0 ≤ level q x) ∧ (level q p ≤ 0 → level q x ≤ 0)}

theorem origin (p : Vec ι) : p ∈ chamber p := fun _ => ⟨id,id⟩

theorem closed (p : Vec ι) : IsClosed (chamber p) := by
  have eq : chamber p = ⋂ q : Form ι,
    (⋂ _ : 0 ≤ level q p, {x | 0 ≤ level q x}) ∩
    (⋂ _ : level q p ≤ 0, {x | level q x ≤ 0}) := by
    ext x
    simp [chamber]
  rw [eq]
  exact isClosed_iInter fun q => IsClosed.inter
    (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_level q))
    (isClosed_iInter fun _ => isClosed_le (continuous_level q) continuous_const)

theorem convex (p : Vec ι) : Convex ℝ (chamber p) := by
  intro x hx y hy u v a b e q
  rw [linearity _ _ _ e]
  exact ⟨fun h => add_nonneg (mul_nonneg a ((hx q).1 h)) (mul_nonneg b ((hy q).1 h)),
    fun h => add_nonpos (mul_nonpos_of_nonneg_of_nonpos a ((hx q).2 h))
      (mul_nonpos_of_nonneg_of_nonpos b ((hy q).2 h))⟩

theorem coordinates (h : p ∈ Icc (0:Vec ι) 1) (e : x ∈ chamber p) :
    x ∈ Icc (0:Vec ι) 1 := by
  have step (i : ι) : 0 ≤ x i ∧ x i ≤ 1 := by
    have a := (e (.single i,.whole,.whole)).1
    have b := (e (.single i,.whole,.middle)).2
    have l : 0 ≤ p i := h.1 i
    have u : p i ≤ 1 := h.2 i
    simp only [level,Letter.atV] at a b
    constructor
    · linarith [a (by linarith)]
    · linarith [b (by linarith)]
  exact ⟨fun i => (step i).1,fun i => (step i).2⟩

theorem compact (h : p ∈ Icc (0:Vec ι) 1) : IsCompact (chamber p) :=
  isCompact_Icc.of_isClosed_subset (closed p) fun _ => coordinates h

theorem flat_branch (q : Form ι) (hx : x ∈ chamber p) (hy : y ∈ chamber p)
    {u v : ℝ} (a : 0 ≤ u) (b : 0 ≤ v) (e : u+v=1) :
    max (level q (u • x + v • y)/2) 0 =
      u*max (level q x/2) 0 + v*max (level q y/2) 0 := by
  have half_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ a/2 := by linarith
  have half_nonpos {a : ℝ} (ha : a ≤ 0) : a/2 ≤ 0 := by linarith
  have hz := convex p hx hy a b e
  rcases le_total 0 (level q p) with t|t
  · rw [max_eq_left (half_nonneg ((hz q).1 t)),max_eq_left (half_nonneg ((hx q).1 t)),
      max_eq_left (half_nonneg ((hy q).1 t)),linearity _ _ _ e]
    ring
  · rw [max_eq_right (half_nonpos ((hz q).2 t)),max_eq_right (half_nonpos ((hx q).2 t)),
      max_eq_right (half_nonpos ((hy q).2 t)),mul_zero,mul_zero,add_zero]

variable [Fintype ι]

theorem stays (e : x ∈ chamber p) (k : ℕ) (z : ι → ℤ) (h : ∀ i, |k*x i-z i| < 1/3) :
    ∀ᶠ t : ℝ in 𝓝 0, x+t • residual k x z ∈ chamber p := by
  apply eventually_all.mpr
  intro q
  by_cases t : level q x = 0
  · filter_upwards with u
    rw [active q x k z h t]
    exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  have v : Tendsto (fun a : ℝ => level q (x+a • residual k x z)) (𝓝 0) (𝓝 (level q x)) := by
    simpa [ContinuousAt] using (show Continuous (fun a : ℝ => level q (x+a • residual k x z))
      by fun_prop).continuousAt (x := 0)
  rcases lt_or_gt_of_ne t with r|r
  · filter_upwards [v.eventually (gt_mem_nhds r)] with u hu
    exact ⟨fun j => False.elim (r.not_ge ((e q).1 j)),fun _ => le_of_lt hu⟩
  · filter_upwards [v.eventually (lt_mem_nhds r)] with u hu
    exact ⟨fun _ => le_of_lt hu,fun j => False.elim (r.not_ge ((e q).2 j))⟩

end FlagResolution.Cells
