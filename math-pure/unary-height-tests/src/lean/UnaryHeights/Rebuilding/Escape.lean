module

public import UnaryHeights.Rebuilding.Tubes

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

variable {X Y : b.SubU i}

theorem full {X : b.SubU Unit} (s : b.Small X) : b.cost ⊤ X = ∞ := by
  obtain ⟨S,h,rfl⟩ := s
  by_contra f
  let c := b.cost ⊤ (b.sect S) + b.T.rel S (b.T.o.pow Unit)
  have finite : c ≠ ∞ := ENNReal.add_ne_top.mpr ⟨f,ClosedSubmoduleSystem.rel_distinct_range_gt_rel h⟩
  let r := c.toReal + 1
  have r0 : 0 ≤ r := by unfold r; positivity
  let D := (b.T.shift r Unit ⟨_,b.T.pow_mem Unit⟩).val
  have d : D ∈ b.T.C Unit := b.T.L_le_C _ (Subtype.property _)
  have x : b.Push (⊤ : b.SubU Unit) := b.form ⊤
  have y := b.pure (X:=b.sect S) ⟨_,h,rfl⟩
  have e : b.T.rel D (b.T.o.pow Unit) = ENNReal.ofReal r := by
    simpa only [Fintype.card_unit,Nat.cast_one,mul_one] using (b.T.pow_le_shift_and_rel_eq r Unit r0).2
  have l : ENNReal.ofReal r ≤ c := e.symm.trans_le <|
    (b.T.toMeasuredSubmoduleSystem.rel_bound_trans D S _).trans (add_le_add_left
      ((b.bounded_target d h).symm.trans_le (b.probe x y d le_top)) _)
  have t := ENNReal.toReal_mono finite l
  rw [ENNReal.toReal_ofReal r0] at t
  exact (lt_add_one c.toReal).not_ge t

theorem contract (a : Matrix k i ℤ) (x : b.Push X) (y : b.Push Y) :
    b.cost (X.map (b.op a)) (Y.map (b.op a)) ≤ b.cost X Y :=
  b.measured.rel_bound_finite_mass_submodule_system a (b.pack X x) (b.pack Y y)

theorem onto (a : Matrix i k ℤ) (j : i) (l : k) (nz : a j l ≠ 0)
    (sub : (b.op a).range ≤ X) :
    X.map (b.op (selImpl ℤ fun _ : Unit => j)) = ⊤ := by
  classical
  apply top_unique
  intro y _
  obtain ⟨u,m⟩ := (Inside.units b.typical _ nz).2 (y ())
  let v := fun x => if x = l then u else 0
  refine ⟨_,sub (show b.op a v ∈ (b.op a).range from ⟨v,rfl⟩),?_⟩
  funext z
  cases z
  rw [op,arithmetic_action_identity_set_like,Function.comp_apply,op,arithmetic_action_eq_sum,Finset.sum_eq_single l]
  · simpa only [v,ite_true] using m
  · intro x _ h
    simp [v,h]
  · simp

theorem no_escape (x : b.Push X) (y : b.Small Y) (d : b.cost X Y ≠ ∞)
    (a : Matrix i k ℤ) (l : (b.op a).range ≤ X) : a = 0 := by
  ext j u
  by_contra nz
  let t := selImpl ℤ fun _ : Unit => j
  have h := b.contract t x (b.pure y)
  rw [show X.map (b.op t) = ⊤ from b.onto a j u nz l,b.full (b.small_image t y)] at h
  exact d (top_unique h)

theorem finite_small (x : b.Push X) (y : b.Small Y) (d : b.cost X Y ≠ ∞) : b.Small X := by
  obtain ⟨k,_,a,S,s,e⟩ := x
  have u := b.no_escape (X:=X) (by exact ⟨_,inferInstance,a,S,s,e⟩) y d a
    (le_sup_right.trans e.le)
  rw [← e,u,op,arithmetic_action_eq_zero_matrix_action_and_direct_sum,LinearMap.range_zero,sup_bot_eq]
  exact s

end Base

end CoveredGeometry
