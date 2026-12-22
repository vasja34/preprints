module

public import UnaryHeights.Observations.Theory

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]
namespace Depth
open LocalExtensions

abbrev mul (n : ℤ) := n • (1 : Matrix Unit Unit ℤ)
def loss (M : MeasuredSubmoduleSystem.{0} ℤ) (n : ℤ) := M.rel (⊤ : M.Sub Unit) ((⊤ : M.Sub Unit).map (mul n))
def nullity (M : MeasuredSubmoduleSystem.{0} ℤ) (n : ℤ) :=
  M.rel ((⊥ : M.Sub Unit).comap (mul n)) ⊥

theorem finite (M : MeasuredSubmoduleSystem.{0} ℤ) (a : M.rel (⊤ : M.Sub Unit) ⊥ ≠ ∞) (n : ℤ) :
    nullity M n = loss M n := by
  let X := (⊤ : M.Sub Unit).map (mul n)
  have f : M.rel X ⊥ ≠ ∞ := ne_top_of_le_ne_top a (M.rel_bound_enn_real le_top _)
  have d := M.rel_identity_enn_real (mul n) (bot_le : (⊥ : M.Sub Unit) ≤ ⊤)
  have g : (⊥ : M.Sub Unit).map (mul n) = ⊥ := bot_unique (comap_submodule_iff.mpr bot_le)
  rw [g,top_inf_eq,M.rel_add (bot_le : (⊥ : M.Sub Unit) ≤ X) le_top,add_comm] at d
  exact (ENNReal.add_right_inj f).mp d.symm

variable (T : ClosedSubmoduleSystem) (r : ℕ)
def layer := Cut.part T.toMeasuredSubmoduleSystem T.o (T.scale r T.o)
  (T.scale_le _ (Nat.cast_nonneg r) _ ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem)

theorem mass : T.rel T.o (T.scale r T.o) = (r : ℝ≥0∞) := by
  have z : T.o ∈ T.L Unit := by simpa only [Sub.n_identity] using T.pow_mem Unit
  have g := gap z 0 r
  simpa only [s_identity ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem,sub_zero,Fintype.card_unit,Nat.cast_one,mul_one,
    ENNReal.ofReal_natCast] using g

theorem length : (layer T r).rel (⊤ : (layer T r).Sub Unit) ⊥ = (r : ℝ≥0∞) := by
  unfold layer
  rw [Cut.rel,Cut.top,Cut.bot,Sub.n_identity,Sub.n_identity]
  exact mass T r

theorem truncate (m : ℕ) :
    T.scale m T.o ⊔ T.scale r T.o = T.scale (min m r : ℕ) T.o := by
  rcases le_total m r with h|h
  · rw [min_eq_left h,sup_eq_left.mpr (sub_add_cancel_sub_nonneg_le (Nat.cast_le.mpr h) ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem)]
  · rw [min_eq_right h,sup_eq_right.mpr (sub_add_cancel_sub_nonneg_le (Nat.cast_le.mpr h) ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem)]

theorem price (A : ArithmeticGaussianGeometry) (p : Nat.Primes) {n : ℤ} (hn : n ≠ 0) :
    loss (layer (place A p) r) n = (min (padicValInt p.val n) r : ℕ) := by
  unfold loss layer mul
  rw [Cut.rel,Cut.image,Cut.top,Sub.n_identity,Sub.n_identity,
    A.subgroup_equiv_prod p _ ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem _ hn,truncate]
  exact mass _ _

theorem costs (A : ArithmeticGaussianGeometry) (p : Nat.Primes) {n : ℤ} (hn : n ≠ 0) :
    nullity (layer (place A p) r) n = (min (padicValInt p.val n) r : ℕ) ∧
    loss (layer (place A p) r) n = (min (padicValInt p.val n) r : ℕ) := by
  rw [finite _ (by rw [length];exact ENNReal.natCast_ne_top _) n,price r A p hn]
  exact ⟨rfl,rfl⟩
end Depth

end HeightTest
