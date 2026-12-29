module

public import FlagResolution.Chambers

/-! # An integral denominator at every extreme point -/

@[expose] public section
noncomputable section
namespace FlagResolution.Cells
open Set Filter Topology

variable {ι : Type} [Fintype ι] {p x : Vec ι}

theorem denominator (e : x ∈ (chamber p).extremePoints ℝ) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 3^Fintype.card ι ∧ ∃ z : ι → ℤ, ∀ i, k*x i = z i := by
  obtain ⟨k,a,b,z,t⟩ := approximation x
  refine ⟨k,a,b,z,?_⟩
  have h := stays e.1 k z t
  have n : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by simpa using (show Continuous (fun u : ℝ => -u) from continuous_neg).tendsto 0
  have v := h.and (n.eventually h)
  obtain ⟨u,⟨l,r⟩,d⟩ := ((v.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  have m : x ∈ openSegment ℝ (x+u • residual k x z) (x+(-u) • residual k x z) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have y : 0 < u := d
  intro i
  have eq := congrFun (e.2 l r m) i
  change x i+u*(k*x i-z i) = x i at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show u*(k*x i-z i) = 0 by linarith)).resolve_left y.ne')

theorem inside_hull {α : Type} (g : Vec ι → α → ℝ) (cont : Continuous g)
    (box : p ∈ Icc (0:Vec ι) 1)
    (lin : ∀ x ∈ chamber p, ∀ y ∈ chamber p, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
      g (u • x + v • y) = u • g x + v • g y)
    {A : Set (α → ℝ)} (fin : A.Finite)
    (test : ∀ x ∈ (chamber p).extremePoints ℝ, g x ∈ A) : g p ∈ convexHull ℝ A := by
  let B := chamber p ∩ g ⁻¹' convexHull ℝ A
  have cb : IsClosed B := (closed p).inter ((fin.isCompact_convexHull ℝ).isClosed.preimage cont)
  have vb : Convex ℝ B := by
    intro x hx y hy u v a b e
    refine ⟨convex p hx.1 hy.1 a b e,?_⟩
    rw [mem_preimage,lin x hx.1 y hy.1 u v a b e]
    exact convex_convexHull ℝ A hx.2 hy.2 a b e
  have sb : (chamber p).extremePoints ℝ ⊆ B :=
    fun _ hx => ⟨hx.1,subset_convexHull ℝ _ (test _ hx)⟩
  have l := closure_minimal (convexHull_min sb vb) cb
  rw [closure_convexHull_extremePoints (compact box) (convex p)] at l
  exact (l (origin _)).2

end FlagResolution.Cells
