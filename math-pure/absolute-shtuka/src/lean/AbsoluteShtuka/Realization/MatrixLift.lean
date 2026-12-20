module

public import AbsoluteShtuka.Realization.Transport

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Realization
open ArithmeticProofFramework AbsoluteShtuka.Realization.Stream AbsoluteShtuka.Ranks
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
variable {A : ArithmeticGaussianGeometry} {p : Nat.Primes} {ι κ : Type} [Fintype ι] [Fintype κ]
variable (h : FixedRanks A) (t : Matrix κ ι (AlgebraicClosureZMod p))

include h in
theorem all_powers (x : C A p ι) (n : ℤ) :
    (phi h p κ ^ n) (image t x) =
    image (t.map (sigma p ^ n : AlgebraicClosureZMod p ≃+* AlgebraicClosureZMod p)) ((phi h p ι ^ n) x) := by
  let s (i : ℤ) := t.map (sigma p ^ i : AlgebraicClosureZMod p ≃+* AlgebraicClosureZMod p)
  have step (i : ℤ) : s (i+1) = (s i).map (sigma p) := by
    unfold s
    rw [add_comm,zpow_add,zpow_one]
    rfl
  change _ = image (s n) _
  have zero : s 0 = t := by unfold s; rw [zpow_zero]; rfl
  have next (i : ℤ) :
      ((phi h p κ ^ (i+1)) (image t x) =
        image (s (i+1)) ((phi h p ι ^ (i+1)) x)) ↔
      ((phi h p κ ^ i) (image t x) = image (s i) ((phi h p ι ^ i) x)) := by
    rw [step,add_comm i,zpow_add,zpow_add,zpow_one,zpow_one,
      Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,← coefficient_action,Equiv.apply_eq_iff_eq]
  induction n using Int.induction_on with
  | zero => rw [zero,zpow_zero,zpow_zero,Equiv.Perm.one_apply,Equiv.Perm.one_apply]
  | succ i ih => exact (next i).mpr ih
  | pred i ih =>
    apply (next _).mp
    rw [sub_add_cancel]
    exact ih

section Rows
variable {K : Type} [Field K] (σ : K ≃+* K) {W : Type} [AddCommGroup W] [Module K W]

omit [Fintype κ] in
theorem component (T : Matrix κ ι K) (z : ι → Stream σ W) (n : ℤ) :
    (fun j => atTime (arithmeticAction (Stream σ W) T z j) n) =
    arithmeticAction W (T.map (σ ^ n : K ≃+* K)) (fun i => atTime (z i) n) := by
  funext j
  let ev : Stream σ W →+ W :=
    ⟨⟨fun y => atTime y n,rfl⟩,fun _ _ => rfl⟩
  change ev (arithmeticAction (Stream σ W) T z j) = _
  rw [arithmetic_action_eq_sum, map_sum, arithmetic_action_eq_sum]
  rfl

omit [Fintype κ] in
theorem row_image (T : Matrix κ ι K) (L : ℤ → Submodule K (ι → W)) :
    (rows σ L).map (arithmeticAction (Stream σ W) T) =
    rows σ (fun n => (L n).map (arithmeticAction W (T.map (σ ^ n : K ≃+* K)))) := by
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨z,hz,rfl⟩ n
    exact ⟨_,hz n,(component σ T z n).symm⟩
  · intro hy
    have pick (n : ℤ) : ∃ u ∈ L n, arithmeticAction W (T.map (σ ^ n : K ≃+* K)) u =
        fun j => atTime (y j) n := hy n
    choose u hu he using pick
    let z : ι → Stream σ W := fun i n => u n i
    refine ⟨z, fun n => hu n, ?_⟩
    funext j n
    exact congrFun ((component σ T z n).trans (he n)) j

omit [Fintype κ] in
theorem row_pre (T : Matrix κ ι K) (L : ℤ → Submodule K (κ → W)) :
    (rows σ L).comap (arithmeticAction (Stream σ W) T) =
    rows σ (fun n => (L n).comap (arithmeticAction W (T.map (σ ^ n : K ≃+* K)))) := by
  apply Submodule.ext
  intro z
  change (∀ n, (fun j => atTime (arithmeticAction (Stream σ W) T z j) n) ∈ L n) ↔ _
  simp_rw [component]
  rfl

omit [Fintype ι] in
theorem row_sum (L N : ℤ → Submodule K (ι → W)) :
    rows σ L ⊔ rows σ N = rows σ (fun n => L n ⊔ N n) := by
  apply Submodule.ext
  intro z
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩ n
    exact Submodule.mem_sup.mpr ⟨_,hx n,_,hy n,rfl⟩
  · intro hz
    have pick (n : ℤ) := Submodule.mem_sup.mp (hz n)
    choose x hx y hy e using pick
    exact ⟨fun i n => x n i, fun n => hx n, fun i n => y n i, fun n => hy n,
      funext fun i => funext fun n => congrFun (e n) i⟩
end Rows

theorem lift_matrix (x : C A p ι) :
    (lift h x).map (arithmeticAction (Space A p) t) = lift h (image t x) := by
  unfold lift present Space
  rw [row_image]
  apply congrArg
  funext n
  rw [all_powers,baseRow,baseRow,image_actual]
  rfl

#print axioms all_powers
#print axioms component
#print axioms row_image
#print axioms row_pre
#print axioms row_sum
#print axioms lift_matrix
end AbsoluteShtuka.Realization
