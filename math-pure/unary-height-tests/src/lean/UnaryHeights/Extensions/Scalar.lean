module

public import UnaryHeights.Extensions.Insert
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.Lift

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
abbrev scalar (q : Nat.Primes) : Matrix Unit Unit ℤ := ((q.val : ℤ) • (1 : Matrix Unit Unit ℤ))

def ker (M : MeasuredSubmoduleSystem.{0} ℤ) (q : Nat.Primes) : ℝ≥0∞ :=
  M.rel ((⊥ : M.Sub Unit).comap (scalar q)) ⊥

def defect (M : MeasuredSubmoduleSystem.{0} ℤ) (q : Nat.Primes) : ℝ≥0∞ :=
  M.rel (⊤ : M.Sub Unit) ((⊤ : M.Sub Unit).map (scalar q))

theorem fixed {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {p q : Nat.Primes} (ht : T.SubmoduleSystemSubCondition p.val) (ne : p ≠ q)
    {X : T.Sub Unit} (hx : X ∈ T.C Unit) : X.map (scalar q) = X := by
  have nd : ¬ p.val ∣ q.val := fun h => ne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp h))
  unfold scalar
  rw [ht X hx _ (Int.natCast_ne_zero.mpr q.2.ne_zero),padicValInt.of_nat,
    multiplicity_eq_zero_of_not_dvd nd,Nat.cast_zero,s_identity hx]

theorem contracted {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {q : Nat.Primes} (ht : T.SubmoduleSystemSubCondition q.val) :
    T.o.map (scalar q) = T.scale 1 T.o := by
  unfold scalar
  rw [ht T.o ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem _ (Int.natCast_ne_zero.mpr q.2.ne_zero),
    padicValInt.self q.2.one_lt,Nat.cast_one]

namespace Bound
variable {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {p q : Nat.Primes} (ht : T.SubmoduleSystemSubCondition p.val) (ne : p ≠ q)
include ht ne
theorem on_layer (D : Index T) :
    (⊥ : (layer T D).Sub Unit).comap (scalar q) = ⊥ ∧
    (⊤ : (layer T D).Sub Unit).map (scalar q) = ⊤ := by
  have h : D.val ⊓ (⊥ : T.Sub Unit).comap (scalar q) ∈ T.C Unit :=
    T.inf_comap_mem_C _ _ D.property _ (T.bot_mem' _)
  have e : D.val ⊓ (⊥ : T.Sub Unit).comap (scalar q) = ⊥ := by
    rw [← fixed ht ne h]
    exact bot_unique (comap_submodule_iff.mpr inf_le_right)
  constructor
  · apply Cut.inj (bot_le : (⊥ : T.Sub Unit) ≤ D.val)
    rw [Cut.inverse,Cut.bot,n_identity,n_identity,inf_comm,e]
  · apply Cut.inj (bot_le : (⊥ : T.Sub Unit) ≤ D.val)
    rw [Cut.image,Cut.top,n_identity,n_identity,fixed ht ne D.2,sup_bot_eq]

theorem unit_on_pre :
    (⊥ : (pre T).Sub Unit).comap (scalar q) = ⊥ ∧
    (⊤ : (pre T).Sub Unit).map (scalar q) = ⊤ := by
  let F := fun d => (layer T d).toSubmoduleSystem
  constructor
  · rw [← sub_eq_bot_product_submodules (N:=F),← comap_submodule_identity_measured_systems]
    exact congrArg (productSubmodulesSub (M:=F)) (funext fun d => (on_layer ht ne d).1)
  · rw [← sub_eq_top_product_submodules (N:=F),← sub_theore_gt]
    exact congrArg (productSubmodulesSub (M:=F)) (funext fun d => (on_layer ht ne d).2)
end Bound

abbrev residue (A : ArithmeticGaussianGeometry) (q : Nat.Primes) := ToOrderEmbeddingOfMapLEIffTheory.submoduleMembershipSumProductFormulas (place A q)
theorem mass (A : ArithmeticGaussianGeometry) (q : Nat.Primes) :
    (place A q).rel (place A q).o ((place A q).scale 1 (place A q).o) = 1 := by
  have h := (A.isPure_and_localRank_eq_rank q (⊤ : A.M.Sub Unit)).2
  have e : A.realize q (⊤ : A.M.Sub Unit) = (place A q).o.pow Unit :=
    (A.specializationData q).realize_top A.mass
  unfold localRank at h
  rw [e,n_identity] at h
  have am : FiniteMassSubmoduleSystem.rank (M:=A.M) (⊤ : A.M.Sub Unit) = 1 := A.mass
  rw [← ENNReal.ofReal_toReal ToOrderEmbeddingOfMapLEIffTheory.rel_distinct_range_gt_rel,h,am,ENNReal.ofReal_one]

theorem killed (A : ArithmeticGaussianGeometry) (q : Nat.Primes) :
    (⊤ : (residue A q).Sub Unit).map (scalar q) = ⊥ ∧
    (residue A q).rel (⊤ : (residue A q).Sub Unit) ⊥ = 1 := by
  let T := place A q
  have b : T.scale 1 T.o ≤ T.o := ToOrderEmbeddingOfMapLEIffTheory.pow_bound_zero_le_one_le
  have e : T.o.map (scalar q) = T.scale 1 T.o := contracted (A.subgroup_equiv_prod q)
  constructor
  · change (⊤ : (SubmoduleSystem.sNeMass _ _ b).Sub Unit).map (scalar q) = ⊥
    apply Cut.inj b
    rw [Cut.image,Cut.top,Cut.bot,n_identity,n_identity,e,sup_idem]
  · change (Cut.part T.toMeasuredSubmoduleSystem T.o (T.scale 1 T.o) b).rel (⊤ : (SubmoduleSystem.sNeMass _ _ b).Sub Unit) ⊥ = 1
    rw [Cut.rel (M:=T.toMeasuredSubmoduleSystem) b,Cut.top,Cut.bot,n_identity,n_identity]
    exact mass A q

end LocalExtensions
