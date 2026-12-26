module

public import SmithLayers.SquareTest
public import SmithLayers.Transpose

@[expose] public section

noncomputable section
namespace SmithLayers.Controls

open SmithLayers.Integral Matrix
open scoped Classical
variable {B E : Type} [Fintype B] [DecidableEq B] (p : Nat.Primes) (q : B → ℤ) (s : ℕ)

def pivoting (x : ℤ) := ¬ (p.val : ℤ) ∣ x
abbrev UnitsAt := {i // pivoting p (q i)}
abbrev LeftAt := {i // ¬ pivoting p (q i)}
abbrev UnitsOut := {i // pivoting p (turned q s i)}
abbrev LeftOut := {i // ¬ pivoting p (turned q s i)}

theorem nonzero {x : ℤ} (t : pivoting p x) : x ≠ 0 :=
  fun e => t (e ▸ dvd_zero _)

def unitMatch : UnitsAt p q ≃ UnitsOut p q s where
  toFun a := ⟨.inl ⟨a.val,nonzero p a.property⟩,a.property⟩
  invFun
    | ⟨.inl a,h⟩ => ⟨a.val,h⟩
    | ⟨.inr _,h⟩ => False.elim (h (dvd_zero _))
  left_inv _ := rfl
  right_inv
    | ⟨.inl _,_⟩ => rfl
    | ⟨.inr _,h⟩ => False.elim (h (dvd_zero _))

abbrev AtTwo := ZMod (p.val^2)

def partition {X : Type} (f : X → ℤ) :
    (X → AtTwo p) ≃+ (UnitsAt p f → AtTwo p) × (LeftAt p f → AtTwo p) :=
  (AddEquiv.arrowCongr (Equiv.sumCompl (fun i => pivoting p (f i))).symm (AddEquiv.refl _)).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℤ (AtTwo p)).toAddEquiv

omit [Fintype B] [DecidableEq B] in
theorem is_unit (a : ∀ i, 0 ≤ q i) (i : UnitsAt p q) :
    IsUnit (q i.val : AtTwo p) := by
  have k := (p.property.coprime_iff_not_dvd.mpr
    (mt Int.natCast_dvd.mpr i.property)).symm.pow_right 2
  have u := (ZMod.isUnit_iff_coprime _ _).mpr k
  rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (a _)] at u
  exact u

def rescale (a : ∀ i, 0 ≤ q i) :
    (UnitsAt p q → AtTwo p) ≃+ (UnitsAt p q → AtTwo p) :=
  (LinearEquiv.piCongrRight (R:=AtTwo p)
    (fun i => LinearEquiv.smulOfUnit (M:=AtTwo p) (is_unit p q a i).unit)).toAddEquiv

def inputAt (a : ∀ i, 0 ≤ q i) :
    (B → AtTwo p) ≃+ (UnitsAt p q → AtTwo p) × (LeftAt p q → AtTwo p) :=
  (partition p q).trans ((rescale p q a).prodCongr (AddEquiv.refl _))

def outputAt :
    (Active q ⊕ Fin s → AtTwo p) ≃+ (UnitsAt p q → AtTwo p) × (LeftOut p q s → AtTwo p) :=
  (partition p (turned q s)).trans
    ((AddEquiv.arrowCongr (unitMatch p q s).symm (AddEquiv.refl _)).prodCongr (AddEquiv.refl _))

end SmithLayers.Controls
