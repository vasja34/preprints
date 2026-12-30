import Observations.Periods
import Observations.SignedSheet
import Observations.Coordinates

/-! Classification of stable readings in the integer comparison.
There is no reference to a value function in the finite-recipe proof. -/
namespace Observations.Signed
open Term

variable {β : Type} {f : Term → β} {x y : Term}

def Sound (f : Term → β) := ∀ x y, x ≃ₛ y → f x = f y
def Stable (f : Term → β) := ∀ x y, f x = f y → ∀ z, f (x ◇ z) = f (y ◇ z)
def readAt (f : Term → β) (i : Int) := f (showForm (readInt i))
def residue (n : Nat) (x : Term) := weight x % n

theorem lookup (h : Sound f) (x : Term) : readAt f (weight x) = f x :=
  h _ _ ((weight_iff _ _).mpr (weight_onto _))

theorem table_stable (h : Sound f) (s : Stable f) : Periods.Translates (readAt f) := by
  intro i j e k
  have g (a : Int) : readAt f (a+k) = f (showForm (readInt a) ◇ showForm (readInt k)) := by
    apply h
    rw [weight_iff,weight,weight_onto,weight_onto,weight_onto]
  rw [g,g]
  exact s _ _ e _

theorem classify (h : Sound f) (s : Stable f) :
    (∀ x y, f x = f y ↔ x ≃ₛ y) ∨
      ∃ n : Nat, 0 < n ∧ ∀ x y, f x = f y ↔ residue n x = residue n y := by
  rcases Periods.orbit (table_stable h s) with a|⟨n,p,g⟩
  · exact .inl (fun x y => by rw [← lookup h x,← lookup h y,a,weight_iff])
  · exact .inr ⟨n,p,fun x y => by rw [← lookup h x,← lookup h y,g]; rfl⟩

theorem residue_sound (n : Nat) : Sound (residue n) :=
  fun x y e => congrArg (fun i : Int => i % n) ((weight_iff x y).mp e)

theorem residue_stable (n : Nat) : Stable (residue n) := by
  intro x y h z
  unfold residue at *
  rw [weight,weight,Int.add_emod,Int.add_emod (weight y),h]

theorem period_exact (n : Nat) (p : 0 < n) :
    (∀ x, 0 ≤ x → x < (n:Int) → residue n (showForm (readInt x)) = x) ∧
    (∀ t, 0 ≤ residue n t ∧ residue n t < n) := by
  exact ⟨fun x b l => by rw [residue,weight_onto,Int.emod_eq_of_lt b l],
    fun _ => ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩⟩

theorem product_descends (h : Sound f) (s : Stable f) (x y z w : Term)
    (p : f x = f y) (q : f z = f w) : f (act x z) = f (act y w) := by
  rcases classify h s with a|⟨n,_,b⟩
  · apply (a _ _).mpr
    exact (change_code ((a x y).mp p) z).trans (change_data _ ((a z w).mp q))
  have e := (b x y).mp p
  have l := (b z w).mp q
  apply (b _ _).mpr
  unfold residue at *
  rw [translate_action,translate_action,Int.mul_emod,Int.mul_emod (weight y),e,l]

theorem swap_criterion (h : Sound f) (s : Stable f) :
    (∀ x y, f (mirror (act x y)) = f (act (mirror x) (mirror y))) ↔ f a = f b := by
  constructor
  · intro g
    exact (g a a).symm
  intro e
  have inv (x : Term) : f (mirror x) = f x := by
    induction x with
    | a => exact e.symm
    | b => exact e
    | c => rfl
    | join x y i j =>
      exact (s _ _ i _).trans ((h _ _ (.swap _ _)).trans
        ((s _ _ j _).trans (h _ _ (.swap _ _))))
  intro x y
  exact (inv _).trans (product_descends h s _ _ _ _ (inv x).symm (inv y).symm)

theorem two_display (h : Sound f) (s : Stable f) (e : f a = f b) :
    ∀ z, f z = f a ∨ f z = f c := by
  have r : f (a ◇ a) = f c :=
    (s _ _ e a).trans (h _ _ ((Eqv.swap b a).trans Eqv.splitC.symm))
  intro z
  induction z with
  | a => exact .inl rfl
  | b => exact .inl e.symm
  | c => exact .inr rfl
  | join x y i j =>
    have g (u v : Term) (p : f x = f u) (q : f y = f v) :
        f (x ◇ y) = f (u ◇ v) :=
      (s _ _ p _).trans ((h _ _ (.swap _ _)).trans
        ((s _ _ q _).trans (h _ _ (.swap _ _))))
    rcases i with i|i <;> rcases j with j|j
    · exact .inr ((g a a i j).trans r)
    · exact .inl ((g a c i j).trans (h _ _ (neutral a)))
    · exact .inl ((g c a i j).trans (h _ _ (first_neutral a)))
    exact .inr ((g c c i j).trans (h _ _ cc))

theorem exactly_two (h : Sound f) (s : Stable f) (e : f a = f b) :
    (∃ u v, f u ≠ f v ∧ ∀ z, f z = f u ∨ f z = f v) ↔ f a ≠ f c := by
  refine ⟨?_,fun d => ⟨a,c,d,two_display h s e⟩⟩
  rintro ⟨u,v,d,_⟩ b
  have all (z) : f z = f c := (two_display h s e z).elim (fun p => p.trans b) id
  exact d ((all _).trans (all _).symm)

end Observations.Signed
