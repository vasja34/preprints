module

public import UnaryHeights.Rebuilding.Scalars

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

namespace Divided
variable {M : SubmoduleSystem.{0} ℤ} {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

theorem diff [DecidableEq i] (a : Matrix k i ℤ) (s : Matrix i k ℤ) (n : ℤ)
    (x : i → M.W) : act M (n • 1 - s * a) x = n • x - act M s (act M a x) := by
  rw [← scale (M:=M) n x]
  simp only [act,@arithmetic_action_identity_matrix_action_and_direct_sum_submodule ℤ _ M.W _ M.mod,@arithmetic_action_identity ℤ _ M.W _ M.mod]

theorem split (a : Matrix k i ℤ) :
    ∃ (u : Matrix i i ℤ) (t : Matrix k k ℤ), ∀ {L : SubmoduleSystem.{0} ℤ}, Divided L →
      (⊥ : L.Sub k).comap a = (⊤ : L.Sub i).map u ∧
      (⊤ : L.Sub i).map a = (⊥ : L.Sub k).comap t := by
  classical
  obtain ⟨s,n,nz,e⟩ := Base.regular a
  refine ⟨n • 1 - s * a,n • 1 - a * s,?_⟩
  intro L h
  constructor
  · apply le_antisymm
    · intro x hx
      change act L a x = 0 at hx
      obtain ⟨v,hv⟩ := (h.coords n nz).2 x
      change n • v = x at hv
      have z : act L a v = 0 := (h.coords n nz).1 (by
        change n • act L a v = n • (0 : k → L.W)
        rw [← map_zsmul,hv,hx,smul_zero])
      refine spec_iff_top.mpr ⟨v,trivial,?_⟩
      change act L (n • 1 - s * a) v = x
      rw [diff,z,map_zero,sub_zero,hv]
    · rw [← comap_submodule_iff,h_identity,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
        ← Matrix.mul_assoc,e,sub_self,matrix_eq_bot]
  · apply le_antisymm
    · rw [← comap_submodule_iff,h_identity,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,e,sub_self,matrix_eq_bot]
    · intro x hx
      change act L (n • 1 - a * s) x = 0 at hx
      rw [diff,sub_eq_zero] at hx
      obtain ⟨v,hv⟩ := (h.coords n nz).2 (act L s x)
      change n • v = _ at hv
      refine spec_iff_top.mpr ⟨v,trivial,(h.coords n nz).1 ?_⟩
      change n • act L a v = n • x
      rw [← map_zsmul,hv,hx]

theorem rows (t : Matrix k i ℤ) (u : Matrix m i ℤ) (P : M.Sub k) (Q : M.Sub m) :
    (P.directSum Q).comap (Matrix.fromRows t u) = P.comap t ⊓ Q.comap u := by
  apply Sub.ext
  intro x
  rw [submodule_system_iff_arithmetic_action,@arithmetic_action_eq_elim ℤ _ M.W _ M.mod]
  exact Iff.rfl

theorem cols (a : Matrix i k ℤ) (c : Matrix i m ℤ) :
    (⊤ : M.Sub (k ⊕ m)).map (Matrix.fromCols a c) = (⊤ : M.Sub k).map a ⊔ (⊤ : M.Sub m).map c := by
  apply Sub.ext
  intro x
  rw [spec_iff_top,add_iff_s_identity]
  constructor
  · rintro ⟨v,_,rfl⟩
    exact ⟨_,⟨_,trivial,rfl⟩,_,⟨_,trivial,rfl⟩,(@arithmetic_action_from_cols ℤ _ M.W _ M.mod _ _ _ _ _ a c v).symm⟩
  · rintro ⟨_,⟨u,_,rfl⟩,_,⟨v,_,rfl⟩,rfl⟩
    exact ⟨Sum.elim u v,trivial,@arithmetic_action_from_cols ℤ _ M.W _ M.mod _ _ _ _ _ a c _⟩

end Divided

end CoveredGeometry
