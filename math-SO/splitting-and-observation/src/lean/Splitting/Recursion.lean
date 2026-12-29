import Splitting.Counting

namespace Splitting
open Term Form Run
universe u
variable {R : Type u}

def readRun (z : R) (t : R → R) : Run → R
  | tip => t z
  | more r => t (readRun z t r)

/-- Only values on Number are used. The negative branch is outside the domain. -/
def readNumber (z : R) (t : R → R) (f : Device) : R :=
  match normal (f a) with
  | mid | neg _ => z
  | pos r => readRun z t r

def Recursor (z : R) (t : R → R) (h : Device → R) : Prop :=
  h zeroMap = z ∧ (∀ f, Number f → h (increment f) = t (h f)) ∧
    ∀ f g, Number f → EquivalentMaps f g → h f = h g

theorem read_number (z : R) (t : R → R) : Recursor z t (readNumber z t) := by
  refine ⟨rfl,?_,?_⟩
  · intro f hf
    unfold readNumber
    rw [show normal (increment f a) = up (normal (f a)) from rfl]
    rcases code_shape hf with h|⟨r,h⟩ <;> rw [h] <;> rfl
  · intro f g _ e
    unfold readNumber
    rw [(normal_iff _ _).mp (e a)]

theorem counting_recursion (z : R) (t : R → R) :
    ∃ h, Recursor z t h ∧ ∀ k, Recursor z t k → ∀ f, Number f → h f = k f := by
  have hn := read_number z t
  refine ⟨readNumber z t,hn,?_⟩
  intro k hk f hf
  refine number_induction (p:=fun g => readNumber z t g = k g) (hn.1.trans hk.1.symm) ?_ ?_ hf
  · intro g hg ih
    rw [hn.2.1 g hg,hk.2.1 g hg,ih]
  · intro g h hg ih e
    exact (hn.2.2 g h hg e).symm.trans (ih.trans (hk.2.2 g h hg e))

theorem sign_exhaustion {f : Device} (hf : AddMap f) :
    Number f ∨ Number (reverseMap f) := by
  have rev := (device_closure hf hf).2.1
  rw [number_iff,number_iff]
  have swap (r : Run) (e : normal (f a) = neg r) : Forward (normal (reverseMap f a)) := by
    have p := reduces (f a)
    rw [e] at p
    have q := (normal_iff _ _).mp (mirror_congr p)
    change normal (reverseMap f a) = normal (mirror (runOf b r)) at q
    rw [mirror_run] at q
    exact .inr ⟨r, q.trans (normal_show (pos r))⟩
  cases e : normal (f a) with
  | mid => exact .inl ⟨hf,.inl rfl⟩
  | pos r => exact .inl ⟨hf,.inr ⟨r,rfl⟩⟩
  | neg r => exact .inr ⟨rev,swap _ e⟩

theorem opposite_counts {f : Device} (p : Number f) (n : Number (reverseMap f)) :
    EquivalentMaps f zeroMap := by
  have h : normal (f a) = mid := by
    rcases code_shape p with e|⟨r,e⟩
    · exact e
    have eq := reduces (f a)
    rw [e] at eq
    have q := (normal_iff _ _).mp (mirror_congr eq)
    change normal (reverseMap f a) = normal (mirror (runOf a r)) at q
    rw [mirror_run] at q
    have neg := q.trans (normal_show (Form.neg r))
    rcases code_shape n with u|⟨s,u⟩ <;> rw [neg] at u <;> contradiction
  exact fun x => (represent (number_device p) x).trans
    (change_code ((normal_iff (f a) c).mpr h) x)

end Splitting
