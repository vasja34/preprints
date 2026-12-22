module

public import UnaryHeights.Finite.Quotient

@[expose] public section

/-! Both translations concern labelled subgroups of one measured quotient.
They require no determinant or cross-prime test. -/

noncomputable section
namespace HeightTest.Level
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions

set_option maxHeartbeats 900000
variable {i j : Type} [Fintype i] [Fintype j]

/-- Fixed level words only use the bottom shift on a unit and seed single names. -/
inductive Common (n : ℕ) : {i : Type} → [Fintype i] → Word i → Prop
  | top (i : Type) [Fintype i] : Common n (.base i)
  | bot (i : Type) [Fintype i] : Common n (.move n (.base i))
  | name (a : Label) : Common n (.seed n (.gen a))
  | add {i j : Type} [Fintype i] [Fintype j] (t : Matrix j i ℤ)
      {x : Word i} {y : Word j} : Common n x → Common n y → Common n (.add t x y)
  | cut {i j : Type} [Fintype i] [Fintype j] (t : Matrix j i ℤ)
      {x : Word i} {y : Word j} : Common n x → Common n y → Common n (.cut t x y)

variable {n : ℕ} {e : Formula i} {f : Formula j} {x : Word i} {y : Word j}

theorem bottom (n : ℕ) (i : Type) [Fintype i] :
    Represents n (.bot i) (.move n (.base i)) := by
  intro A p
  simp only [Word.run, Rat.cast_natCast]
  exact floor A p n i

theorem whole (n : ℕ) (i : Type) [Fintype i] :
    Represents n ((SubmoduleEval.bot i).comap (0 : Matrix i i ℤ)) (.base i) := by
  intro A p
  change lift A p n ((⊥ : (Q A p n).Sub i).comap (0 : Matrix i i ℤ)) = _
  rw [comap_submodule_eq_top]
  exact top_lift _ _ _ _

theorem Represents.add (u : Represents n e x) (v : Represents n f y) (t : Matrix j i ℤ) :
    Represents n ((e.map t).sup f) (.add t x y) := by
  intro A p
  change lift A p n ((read A p n e).map t ⊔ read A p n f) = _
  rw [sum_lift, u A p, v A p]
  rfl

theorem Represents.cut (u : Represents n e x) (v : Represents n f y) (t : Matrix j i ℤ) :
    Represents n (e.inf (f.comap t)) (.cut t x y) := by
  intro A p
  change lift A p n (read A p n e ⊓ (read A p n f).comap t) = _
  rw [meet_lift, u A p, v A p]
  rfl

theorem to_formula (h : Common n x) : ∃ e : Formula i, Represents n e x := by
  induction h with
  | top j => exact ⟨_, whole n j⟩
  | bot j => exact ⟨_, bottom n j⟩
  | name a => exact ⟨.gen a, fun A p => named_lift A p n a⟩
  | add t _ _ u v =>
    obtain ⟨e,h⟩ := u
    obtain ⟨f,g⟩ := v
    exact ⟨_, h.add g t⟩
  | cut t _ _ u v =>
    obtain ⟨e,h⟩ := u
    obtain ⟨f,g⟩ := v
    exact ⟨_, h.cut g t⟩

theorem to_word (n : ℕ) (e : Formula i) : ∃ x : Word i, Common n x ∧ Represents n e x := by
  classical
  induction e with
  | gen a => exact ⟨_, .name a, fun A p => named_lift A p n a⟩
  | bot j => exact ⟨_, .bot j, bottom n j⟩
  | inf e f h k =>
    obtain ⟨x,a,u⟩ := h
    obtain ⟨y,b,v⟩ := k
    refine ⟨_, .cut 1 a b, ?_⟩
    intro A p
    have z := u.cut v 1 A p
    change lift A p n (read A p n e ⊓ (read A p n f).comap 1) = _ at z
    rw [comap_one] at z
    exact z
  | sup e f h k =>
    obtain ⟨x,a,u⟩ := h
    obtain ⟨y,b,v⟩ := k
    refine ⟨_, .add 1 a b, ?_⟩
    intro A p
    have z := u.add v 1 A p
    change lift A p n ((read A p n e).map 1 ⊔ read A p n f) = _ at z
    rw [matrix_eq_s] at z
    exact z
  | @map i j _ _ t e h =>
    obtain ⟨x,a,u⟩ := h
    refine ⟨_, .add t a (.bot j), ?_⟩
    intro A p
    have z := u.add (bottom n j) t A p
    change lift A p n ((read A p n e).map t ⊔ ⊥) = _ at z
    rw [sup_bot_eq] at z
    exact z
  | @comap i j _ _ t e h =>
    obtain ⟨x,a,u⟩ := h
    refine ⟨_, .cut t (.top i) a, ?_⟩
    intro A p
    have z := (whole n i).cut u t A p
    change lift A p n ((⊥ : (Q A p n).Sub i).comap (0 : Matrix i i ℤ) ⊓
      (read A p n e).comap t) = _ at z
    rw [comap_submodule_eq_top, top_inf_eq] at z
    exact z

variable (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (n : ℕ)

def SameTable := ∀ {i : Type} [Fintype i] (e : Formula i), weight A p n e = weight B p n e

def SameLevel := ∀ {i : Type} [Fintype i] (x : Word i), Common n x →
  x.height A p = x.height B p

theorem translation : SameTable A B p n ↔ SameLevel A B p n := by
  constructor
  · intro t _ _ x h
    obtain ⟨e,r⟩ := to_formula h
    have eq := t e
    rwa [weight_height A p n r, weight_height B p n r, add_left_inj] at eq
  · intro c _ _ e
    obtain ⟨x,h,r⟩ := to_word n e
    rw [weight_height A p n r, weight_height B p n r, c x h]

theorem table_of_transfer (h : Line A B p) : SameTable A B p n :=
  (translation A B p n).mpr fun x _ => lines.mp h x

end HeightTest.Level
