module

public import CommonBounds.Continuation

/-! # Affinely independent continuations sharing the same optimal strips -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set

variable {p R b r s t a z : ℝ}

/-- Evaluate a putative affine relation just after its earliest nonzero term separates. -/
theorem ordered_departures (u : ℝ → ℝ) (v : Ioo a z → Icc a z → ℝ)
    (same : ∀ i j, j.val ≤ i.val → v i j = u j.val)
    (different : ∀ i j, i.val < j.val → u j.val < v i j) :
    AffineIndependent ℝ v := by
  classical
  rw [affineIndependent_iff]
  intro S w h e x hx
  by_contra x0
  let T := S.filter (fun i => w i ≠ 0)
  have hT : T.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,x0⟩⟩
  let i := T.min' hT
  have hi : i ∈ T := T.min'_mem hT
  let U := insert z ((T.erase i).image Subtype.val)
  have hz : z ∈ U := Finset.mem_insert_self _ _
  have hU : U.Nonempty := ⟨z,hz⟩
  have l : i.val < U.min' hU := by
    apply (Finset.lt_min'_iff _ _).mpr
    intro y hy
    rcases Finset.mem_insert.mp hy with m|m
    · rw [m]
      exact i.property.2
    obtain ⟨j,g,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨neq,ht⟩ := Finset.mem_erase.mp g
    exact (lt_of_le_of_ne (T.min'_le j ht) (Ne.symm neq) : i < j)
  let j : Icc a z := ⟨_,(i.property.1.trans l).le,U.min'_le z hz⟩
  have m := congrFun e j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at m
  have q : ∑ b ∈ S, w b*(v b j-u j.val) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,h,zero_mul,m,sub_zero]
  obtain ⟨g,f⟩ := Finset.mem_filter.mp hi
  rw [Finset.sum_eq_single_of_mem i g] at q
  · exact (mul_ne_zero f (sub_pos.mpr (different i j l)).ne') q
  intro y hy ny
  by_cases b : w y = 0
  · rw [b,zero_mul]
  have p : y ∈ T.erase i := Finset.mem_erase.mpr ⟨ny,Finset.mem_filter.mpr ⟨hy,b⟩⟩
  have r : y.val ∈ U := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val p)
  rw [same y j (U.min'_le _ r),sub_self,mul_zero]

theorem Cut.family (f : Cut p R b r s) (i : 0 < a) :
    (∀ w : Ioo a s, OptimumStrip p R a (tangentLaw p w.val)) ∧
    AffineIndependent ℝ (fun w : Ioo a s => fun y : Icc a s => tangentLaw p w.val y.val y.val) := by
  have g (w : Ioo a s) := f.earlier (i.trans w.property.1) w.property.2.le
  refine ⟨fun w => (g w).optimal w.property.1.le,
    ordered_departures (coreLevel (powerIndex p)) _ ?_ ?_⟩
  · intro w y o
    exact (g w).diagonal (i.trans_le y.property.1) o
  intro w y o
  exact (g w).departure o (y.property.2.trans_lt f.lt)

theorem independent_diagonals (i : 1 < p) (j : 0 < R) (g : R ≤ 1) (ok : Feasible p R) :
    ∃ z, 0 < z ∧ z ≤ 1 ∧ ∀ ⦃a⦄, 0 < a → a < z →
      (∀ w : Ioo a z, OptimumStrip p R a (tangentLaw p w.val)) ∧
      AffineIndependent ℝ (fun w : Ioo a z => fun y : Icc a z => tangentLaw p w.val y.val y.val) := by
  obtain ⟨b,r,f⟩ := local_data i j g ok
  obtain ⟨z,l,m,n⟩ := early_slope (alpha_range i).1 (alpha_range i).2 f.radius
  have k : Cut p R b r z := ⟨f,l,m,n⟩
  exact ⟨z,l,k.lt.le.trans f.fit,fun _ h _ => k.family h⟩

theorem local_not_convex :
    Feasible 2 (1/2) ∧ ¬ Bends 0 1 (fun t => t-localPower 2 (1/2) t) := by
  constructor
  · intro t _ _
    rw [Real.rpow_two]
    nlinarith [sq_nonneg (t-1)]
  intro h
  have u := h (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) ≤ 3/4 by norm_num)
    (show (3/4:ℝ) ≤ 1 by norm_num) le_rfl
  norm_num [Chord,localPower,Real.rpow_two] at u

end CommonBounds
