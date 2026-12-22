module

public import UnaryHeights.Rebuilding.Cantor

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

def Balanced (A : ArithmeticGaussianGeometry) := ∀ p q,
  LocalExtensions.ker (place A p).toMeasuredSubmoduleSystem q = 0 ∧ defect (place A p).toMeasuredSubmoduleSystem q = 0

namespace Divided
variable (M : CompleteMeasuredSubmoduleSystem.{0} ℤ)
theorem prime (q : Nat.Primes) (e : LocalExtensions.ker M.toMeasuredSubmoduleSystem q = 0 ∧
    defect M.toMeasuredSubmoduleSystem q = 0) : Function.Bijective (fun x : M.W => q.val • x) := by
  have a : (⊤ : M.Sub Unit).map (scalar q) = ⊤ := top_unique (M.strict e.2)
  have c : (⊥ : M.Sub Unit).comap (scalar q) = ⊥ := bot_unique (M.strict e.1)
  constructor
  · intro x y h
    change q.val • x = q.val • y at h
    have m : (fun _ : Unit => x-y) ∈ ((⊥ : M.Sub Unit).comap (scalar q)).val := by
      change act M.toSubmoduleSystem (scalar q) _ = 0
      funext j
      cases j
      rw [act,Free.eval M,smul_sub,h,sub_self]
      rfl
    rw [c] at m
    exact sub_eq_zero.mp (congrFun (show (fun _ : Unit => x-y) = 0 from m) ())
  · intro x
    have m : (fun _ : Unit => x) ∈ ((⊤ : M.Sub Unit).map (scalar q)).val := by rw [a];trivial
    obtain ⟨v,_,d⟩ := spec_iff_top.mp m
    exact ⟨v (),(Free.eval M q v).symm.trans (congrFun d ())⟩

theorem all_primes : Divided M.toSubmoduleSystem ↔ ∀ q : Nat.Primes,
    LocalExtensions.ker M.toMeasuredSubmoduleSystem q = 0 ∧ defect M.toMeasuredSubmoduleSystem q = 0 := by
  constructor
  · intro h q
    have z := h.tests Unit q.val (Int.natCast_ne_zero.mpr q.2.ne_zero)
    exact ⟨M.rel_eq_zero_of_le z.2.le,M.rel_eq_zero_of_le z.1.ge⟩
  · intro e
    have d (n : ℕ) (nz : n ≠ 0) : Function.Bijective (fun x : M.W => n • x) := by
      induction n using Nat.recOnMul with
      | zero => exact (nz rfl).elim
      | one =>
        simp only [one_smul]
        exact Function.bijective_id
      | prime q h => exact prime M ⟨q,h⟩ (e _)
      | mul a b ha hb =>
        simp only [mul_smul]
        exact (ha (left_ne_zero_of_mul nz)).comp (hb (right_ne_zero_of_mul nz))
    intro n nz
    cases n with
    | ofNat n =>
      change Function.Bijective (fun x : M.W => (n : ℤ) • x)
      simp only [natCast_zsmul]
      exact d n (by rintro rfl;exact nz rfl)
    | negSucc n =>
      rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by simp [Int.negSucc_eq]]
      simp only [neg_zsmul,natCast_zsmul]
      exact (AddEquiv.neg M.W).bijective.comp (d _ (Nat.succ_ne_zero n))

end Divided
open MinimalSystems

theorem balance (A : ArithmeticGaussianGeometry) : Divisible A ↔ Balanced A :=
  forall_congr' fun p => Divided.all_primes (place A p).toCompleteMeasuredSubmoduleSystem

theorem observable {A : ArithmeticGaussianGeometry} (m : Minimal A) :
    Balanced A ↔ ∀ p, Seen (place A p) := by
  constructor
  · intro e p X Y test
    have d := (balance A).mpr e
    let g := (Data.self A).atPrime d p
    have r : Function.Surjective (g.app Unit) :=
      ((Data.self A).bijective d m (fun _ _ _ D h => ⟨_,h,rfl⟩) p Unit).2
    obtain ⟨U,rfl⟩ := r X
    obtain ⟨V,rfl⟩ := r Y
    have reflect {P Q} (l : g.app Unit P ≤ g.app Unit Q) : P ≤ Q :=
      (place (rebuild A) p).strict
        ((((Data.self A).metric d p Unit P Q).symm).trans ((place A p).rel_eq_zero_of_le l))
    apply g.mono
    apply detects_all A p
    intro D a
    obtain ⟨S,s,rfl⟩ := Data.inclusion_full A p Unit D a
    apply reflect
    rw [Hom.app_identity]
    have b : g.app Unit (((Data.inclusion A).j p).j S) = S := (Data.self A).agreed d p s
    rw [b]
    exact test S s
  · exact fun h p q => detected (A.subgroup_equiv_prod p) (h p) q

end CoveredGeometry
