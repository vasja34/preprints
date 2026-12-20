module

public import AbsoluteShtuka.Profiles.Separation

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.MapRelIffMapInfTheory AbsoluteShtuka.Realization
open scoped ENNReal
set_option maxHeartbeats 1800000

abbrev mult (q : ℤ) := q • (1 : Matrix Unit Unit ℤ)
def Regular (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :=
  ∀ q : ℤ, q ≠ 0 → (⊥ : (localD A p).Sub Unit).comap (mult q) = ⊥
def width (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :=
  (A.pl p).T.rel (⊤ : (localD A p).Sub Unit) ((⊤ : (localD A p).Sub Unit).map (disc p))

namespace Window
variable {T : ClosedSubmoduleSystem} {p : Nat.Primes} (w : Window T p)

theorem regular_window (b : w.B = ⊥) (v : w.V ≤ w.U) (q : ℤ) (e : q ≠ 0) :
    (⊥ : w.D.toSubmoduleSystem.Sub Unit).comap (mult q) = ⊥ := by
  have small : w.V ⊓ (⊥ : w.M.toSubmoduleSystem.Sub Unit).comap (mult q) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right _ v).trans (w.regular _ e).le)
  apply w.inject
  unfold lift
  erw [comap_submodule_identity_product_submodules,sub_identity_measured_systems,w.low,rows,Sub.n_identity,Sub.n_identity,Sub.n_identity,b,
    cols_pre,cols_inf,inf_comm _ w.U,w.regular _ e,inf_comm _ w.V,small]

theorem width_window (b : w.B = ⊥) :
    w.D.rel (⊤ : w.D.toSubmoduleSystem.Sub Unit) ((⊤ : w.D.toSubmoduleSystem.Sub Unit).map (disc p)) =
      1 + w.M.rel w.V (w.V.map (disc p)) := by
  change w.M.rel (subProductSubmodules (hBA:=w.span) (⊤ : w.D.toSubmoduleSystem.Sub Unit)) (subProductSubmodules (hBA:=w.span) _) = _
  erw [matrix_identity_product_submodules,sub_identity_product_submodules,w.low,rows,Sub.n_identity,Sub.n_identity,Sub.n_identity,b,cols_map,
    cols_sup,sup_bot_eq,sup_bot_eq,cols_index,w.length]
end Window

theorem width_survives (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    width (Domain.reduce A) p = width A p := by
  let T := ((LocalCore.shrink A).pl p).T
  let f := Domain.inc T
  change T.rel (f.app Unit ⊤) (f.app Unit ((⊤ : (Domain.core T).Sub Unit).map (disc p))) =
    T.rel (⊤ : T.Sub Unit) ((⊤ : T.Sub Unit).map (disc p))
  rw [Hom.app_map,Hom.app_eq_top]

theorem regular_survives {A : ArithmeticGaussianGeometry} {p : Nat.Primes} (h : Regular A p) :
    Regular (Domain.reduce A) p := by
  let T := ((LocalCore.shrink A).pl p).T
  let f := Domain.inc T
  intro q e
  apply Domain.inject T
  change f.app Unit ((⊥ : (Domain.core T).Sub Unit).comap (mult q)) = f.app Unit ⊥
  rw [Hom.app_comap,Hom.app_eq_bot]
  exact h q e

theorem width_forced {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} (h : MeasuredAt A B p) :
    width A p = width B p := by
  obtain ⟨f,m⟩ := h
  have e := m ⊤ ((⊤ : (localD A p).Sub Unit).map (disc p))
  rw [Hom.app_map,Hom.app_eq_top] at e
  exact e.symm

#print axioms Window.regular_window
#print axioms Window.width_window
#print axioms regular_survives
#print axioms width_survives
#print axioms width_forced
end AbsoluteShtuka.Profiles
