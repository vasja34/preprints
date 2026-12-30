import Observations.ImagePoints

/-! Terms in one multiplication with only C named. -/
namespace Observations.Signed
open Term Form Run

/-- Syntax with variables of any type and no named assembly except C.
    The product has no name for a unit. -/
inductive SheetExpr (V : Type) where
  | var (i : V)
  | zero
  | pair (p q : SheetExpr V)
  | bar (p : SheetExpr V)
  | prod (p q : SheetExpr V)

variable {V : Type} {d e : Term}

def interpret (d : Term) (X : V → Term) : SheetExpr V → Term
  | .var i => X i
  | .zero => c
  | .pair p q => interpret d X p ◇ interpret d X q
  | .bar p => mirror (interpret d X p)
  | .prod p q => law d (interpret d X p) (interpret d X q)

def IdentityAt (d : Term) (p q : SheetExpr V) : Prop :=
  ∀ X, interpret d X p ≃ₛ interpret d X q

def degreeBound : SheetExpr V → Nat
  | .var _ => 1
  | .zero => 0
  | .pair p q => max (degreeBound p) (degreeBound q)
  | .bar p => degreeBound p
  | .prod p q => degreeBound p + degreeBound q

theorem interpret_congr {X Y : V → Term} (d : Term) (eq : ∀ i, X i ≃ₛ Y i)
    (p : SheetExpr V) : interpret d X p ≃ₛ interpret d Y p := by
  induction p with
  | var i => exact eq i
  | zero => exact .refl _
  | pair _ _ hp hq => exact .pair hp hq
  | bar _ hp => exact mirror_congr hp
  | prod _ _ hp hq => exact change_data d ((change_code hp _).trans (change_data _ hq))

/-- On the reference sheet, simultaneous substitution z[Xᵢ] gives an
    explicit bound depending only on the shape of the expression. -/
theorem scaled_degree (X : V → Term) (p : SheetExpr V) :
    DegreeAtMost (degreeBound p) (fun z => interpret a (fun i => act z (X i)) p) := by
  induction p with
  | var i => exact degree_congr (degree_scale (X i) degree_variable) (fun z => interchange _ _)
  | zero => exact degree_constant _ _
  | pair p q hp hq =>
    exact degree_join (degree_weaken hp (Nat.le_max_left _ _))
      (degree_weaken hq (Nat.le_max_right _ _))
  | bar _ hp => exact degree_mirror hp
  | prod _ _ hp hq =>
    have result := degree_product hp hq
    exact result

theorem difference_degree (X : V → Term) (p q : SheetExpr V) :
    DegreeAtMost (max (degreeBound p) (degreeBound q))
      (fun z => gap (interpret a (fun i => act z (X i)) p)
        (interpret a (fun i => act z (X i)) q)) :=
  degree_join (degree_weaken (scaled_degree X p) (Nat.le_max_left _ _))
    (degree_weaken (degree_mirror (scaled_degree X q)) (Nat.le_max_right _ _))


theorem scale_product (d x y : Term) :
    act d (law d x y) ≃ₛ law a (act d x) (act d y) :=
  (change_data d (same_order (lawful d) (lawful x) y)).trans
    (nesting_action d x (act d y)).symm

theorem interpret_scale (d : Term) (X : V → Term) (p : SheetExpr V) :
    act d (interpret d X p) ≃ₛ interpret a (fun i => act d (X i)) p := by
  induction p with
  | var _ => exact .refl _
  | zero => exact act_neutral d
  | pair _ _ hp hq => exact (join_data _ _ _).trans (.pair hp hq)
  | bar _ hp => exact (must_reverse (lawful d) _).trans (mirror_congr hp)
  | prod _ _ hp hq =>
    exact (scale_product d _ _).trans ((change_code hp _).trans (change_data _ hq))

theorem identity_on_image {p q : SheetExpr V} (valid : IdentityAt d p q)
    (X : V → Term) (t : Term) :
    interpret a (fun i => act (act d t) (X i)) p ≃ₛ
      interpret a (fun i => act (act d t) (X i)) q := by
  let Y (i : V) := act t (X i)
  have move (w : SheetExpr V) : interpret a (fun i => act (act d t) (X i)) w ≃ₛ
      act d (interpret d Y w) :=
    (interpret_congr a (fun i => nesting_action d t (X i)) w).trans
      (interpret_scale d Y w).symm
  exact (move p).trans ((change_data _ (valid Y)).trans (move q).symm)

/-- Reflection at every tuple in the reference product requires the root
    argument. Restriction from the reference product needs only injectivity. -/
theorem identity_reference (hd : ¬ d ≃ₛ c) (p q : SheetExpr V) :
    IdentityAt d p q ↔ IdentityAt a p q := by
  constructor
  · intro valid X
    have zeros := zero_on_image hd (difference_degree X p q)
      (fun t => (offset_zero _ _).mpr (identity_on_image valid X t))
    exact (offset_zero _ _).mp (zeros a)
  · intro valid X
    apply (faithful d hd _ _).mp
    exact (interpret_scale d X p).trans ((valid _).trans (interpret_scale d X q).symm)

/-- Every pair of nonneutral coefficients has exactly the same parameter-free
    identities, for an arbitrary variable type and any two finite expressions. -/
theorem same_identities (hd : ¬ d ≃ₛ c) (he : ¬ e ≃ₛ c) (p q : SheetExpr V) :
    IdentityAt d p q ↔ IdentityAt e p q :=
  (identity_reference hd p q).trans (identity_reference he p q).symm

/-- The nonneutral hypothesis is sharp. -/
theorem collapsed_square (d : Term) :
    IdentityAt d (.prod (.var ()) (.var ())) .zero ↔ d ≃ₛ c := by
  constructor
  · intro all
    have eq : law d a a ≃ₛ c := all (fun _ => a)
    rw [observe_mark] at eq
    exact eq
  · intro eq X
    exact change_code eq _

end Observations.Signed
