module

public import CommonBounds.Independence
public import CommonBounds.Touch

/-! # A single equality specifies both strips and leaves independent continuations -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set

variable {p R b r s t u : ℝ} {B : Sheet}

theorem Cut.one_reading (f : Cut p R b r s) (t0 : 0 < t) (ts : t ≤ s)
    (tu : t ≤ u) (uw : u < changePower (powerIndex p) t)
    (h : Shaped B) (c : Covers (BelowDiag (localPower p R)) B) :
    B t u = stripValue p t u ↔ OptimumStrip p R t B := by
  have tr := ts.trans_lt f.lt
  constructor
  · intro same
    have mark := f.meets c
    have q : Continuous (changePower (powerIndex p)) :=
      Real.continuous_rpow_const (sub_nonneg.mpr (alpha_range f.power).2.le)
    have w : ∀ ⦃x y⦄, UnitPt x → UnitPt y → min x y ≤ t → B x y = stripValue p x y :=
      fun _ _ i j v => f.arm.two_strips q.continuousOn f.local_fit.slope.1.continuousOn
        (fun _ a b => f.local_fit.pos a b) h mark t0 tr.le tu uw (Or.inl same) i j v
    refine ⟨h,c,@w,?_⟩
    intro D d k x y i j v
    rw [w i j v]
    exact f.bound k d i j (v.trans tr.le)
  · intro z
    exact z.2.2.1 ⟨t0.le,tr.le.trans f.fit⟩
      ⟨t0.le.trans tu,uw.le.trans (f.arm.bound t0.le tr.le)⟩ (min_le_left _ _)

theorem sharp_strips (i : 1 < p) (j : 0 < R) (g : R ≤ 1) (ok : Feasible p R) :
    ∃ z, 0 < z ∧ z ≤ 1 ∧ ∀ ⦃a⦄, 0 < a → a < z →
      (∀ ⦃u⦄, a ≤ u → u < a^(1/p:ℝ) → ∀ ⦃B⦄, Shaped B → Covers (BelowDiag (localPower p R)) B →
        (B a u = stripValue p a u ↔ OptimumStrip p R a B)) ∧
      (∀ w : Ioo a z, OptimumStrip p R a (tangentLaw p w.val)) ∧
      AffineIndependent ℝ (fun w : Ioo a z => fun y : Icc a z => tangentLaw p w.val y.val y.val) := by
  obtain ⟨b,r,f⟩ := local_data i j g ok
  obtain ⟨z,l,m,n⟩ := early_slope (alpha_range i).1 (alpha_range i).2 f.radius
  have k : Cut p R b r z := ⟨f,l,m,n⟩
  refine ⟨z,l,k.lt.le.trans f.fit,?_⟩
  intro a a0 az
  refine ⟨?_,k.family a0⟩
  intro v av vw D h c
  exact k.one_reading a0 az.le av (by
    have : 0 < p := zero_lt_one.trans i
    rwa [changePower,show 1-powerIndex p = 1/p by unfold powerIndex; field_simp; ring]) h c

end CommonBounds
