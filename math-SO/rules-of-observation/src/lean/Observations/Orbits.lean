import Observations.Cycles
import Observations.Words

/-! Least index and period for fixed inputs and the entire operation.
No cancellation or finiteness of the alphabet is required. -/
namespace Observations.Cycles
open Tables

variable {p r a b : Nat} {R : Nat → Nat → Prop}

def Exact (R : Nat → Nat → Prop) (p r : Nat) := 0 < p ∧ 0 < r ∧
  ∀ a b, 0 < a → 0 < b → (R a b ↔ Pattern p r a b)

def Classified (R : Nat → Nat → Prop) :=
  (∀ a b, 0 < a → 0 < b → (R a b ↔ a=b)) ∨
  ∃ p r, Exact R p r ∧ ∀ a b, Exact R a b → p=a ∧ r=b

theorem bound_from_collision (e : Exact R p r) (ha : 0 < a) (hb : 0 < b)
    (g : R a (a+b)) : p ≤ a ∧ r ≤ b := by
  rcases (e.2.2 a _ ha (by omega)).mp g with h|⟨z,_,f⟩
  · omega
  obtain ⟨i,j,h⟩ := Nat.mod_eq_mod_iff.mp f
  have l : j < i := by
    apply Nat.lt_of_not_ge
    intro w
    have := Nat.mul_le_mul_right r w
    omega
  have := Nat.mul_le_mul_right r (show j+1 ≤ i by omega)
  rw [Nat.succ_mul] at this
  omega

theorem own_collision (e : Exact R p r) : R p (p+r) := by
  have := e.1
  exact (e.2.2 _ _ e.1 (by omega)).mpr (.inr ⟨Nat.le_refl _,by omega,(Nat.add_mod_right _ _).symm⟩)

theorem unique_cycle (u : Exact R p r) (v : Exact R a b) : p=a ∧ r=b := by
  have := bound_from_collision u v.1 v.2.1 (own_collision v)
  have := bound_from_collision v u.1 u.2.1 (own_collision u)
  omega

theorem full_classification (e : Equivalence R) (s : Advances R) : Classified R := by
  by_cases h : ∃ a b, 0 < a ∧ a < b ∧ R a b
  · obtain ⟨i,j,l,t,f⟩ := classification e s h
    exact .inr ⟨i,j,⟨l,t,f⟩,fun _ _ => unique_cycle ⟨l,t,f⟩⟩
  refine .inl (fun x y a b => ⟨fun g => ?_,fun d => d ▸ e.refl _⟩)
  have l : ¬x < y := fun t => h ⟨x,y,a,t,g⟩
  have r : ¬y < x := fun t => h ⟨y,x,b,t,e.symm g⟩
  omega

variable {α : Type}

theorem word_orbit (S : α → List α → Prop) (x : List α) :
    Classified (fun a b => Eqw S (copies x a) (copies x b)) :=
  full_classification ⟨fun _ => same _,Eqw.back,Eqw.chain⟩
    (fun _ _ _ _ h => advance h)

theorem maps_orbit (S : α → List α → Prop) : Classified (SameMaps S) := by
  refine full_classification ⟨fun _ _ _ => same _,?_,?_⟩ ?_
  · exact fun h u p => (h u p).back
  · exact fun h g u p => (h u p).chain (g u p)
  exact fun _ _ _ _ h l u p => advance (h u p) l

theorem maps_scale (S : α → List α → Prop) (h : SameMaps S a b) (n : Nat) :
    SameMaps S (a*n) (b*n) := by
  intro u p
  rw [← copies_mul,← copies_mul]
  exact copies_preserve (h u p) _

end Observations.Cycles
