import Splitting.Alignment

/-! External coordinates. The normal form and the lamp do not depend on this module. -/
namespace Splitting
open Term Form Run

def strokes : Run → Nat
  | tip => 0
  | more r => strokes r + 1

def grow : Nat → Run
  | 0 => tip
  | n+1 => more (grow n)

theorem length_grow (n : Nat) : strokes (grow n) = n := by
  induction n <;> simp_all [strokes,grow]

theorem grow_length (r : Run) : grow (strokes r) = r := by
  induction r <;> simp_all [strokes,grow]


def value : Form → Int
  | mid => 0
  | pos n => Int.ofNat (strokes n + 1)
  | neg n => Int.negSucc (strokes n)

def readInt : Int → Form
  | Int.ofNat 0 => mid
  | Int.ofNat (n+1) => pos (grow n)
  | Int.negSucc n => neg (grow n)

theorem read_value (s : Form) : readInt (value s) = s := by
  cases s <;> simp only [value,readInt,grow_length]

theorem value_read (n : Int) : value (readInt n) = n := by
  cases n with
  | ofNat m => cases m <;> simp [readInt,value,length_grow]
  | negSucc n => simp [readInt,value,length_grow]

theorem value_up (s : Form) : value (up s) = value s + 1 := by
  cases s with
  | neg n => cases n <;> simp [up,value,strokes] <;> omega
  | _ => simp [up,value,strokes] <;> omega

theorem value_down (s : Form) : value (down s) = value s - 1 := by
  have h := value_up (down s)
  rw [cancel_down] at h
  omega

def weight : Term → Int
  | a => 1
  | b => -1
  | c => 0
  | x ◇ y => weight x + weight y

theorem chart (x : Term) (s : Form) :
    value (feed x s) = value s + weight x := by
  induction x generalizing s with
  | a => exact value_up s
  | b => exact value_down s
  | c => simp [feed,weight]
  | join x y hx hy => simp only [feed, weight, hx, hy, Int.add_assoc]

theorem agreement (x : Term) : value (normal x) = weight x := by
  simpa only [normal,value,Int.zero_add] using chart x mid

theorem weight_iff (x y : Term) : x ≃ₛ y ↔ weight x = weight y := by
  rw [normal_iff,← agreement,← agreement]
  exact ⟨congrArg value,fun h => by simpa only [read_value] using congrArg readInt h⟩

theorem weight_onto (n : Int) : weight (showForm (readInt n)) = n := by
  rw [← agreement,normal_show,value_read]

theorem reflected (x : Term) : weight (mirror x) = -weight x := by
  induction x with
  | join x y hx hy => simp only [mirror,weight,hx,hy]; omega
  | _ => rfl

theorem no_orientation (x y : Term) : mirror x ≃ₛ mirror y ↔ x ≃ₛ y := by
  rw [weight_iff,weight_iff,reflected,reflected]
  omega


theorem translate_action (x y : Term) : weight (act x y) = weight x * weight y := by
  induction x with
  | a | c => simp [act,weight]
  | b => simp [act,weight,reflected]
  | join u v hu hv => simp only [act,weight,hu,hv,Int.add_mul]

theorem translate_law (d x y : Term) :
    weight (law d x y) = weight d * (weight x * weight y) := by
  simp only [law,translate_action]

theorem edge_chart (x y : Term) :
    Tells (PairOf x y) ↔ weight y = weight x + 1 ∨ weight y = weight x - 1 := by
  rw [two_settings, Adjacent, weight_iff, weight_iff, weight, weight, weight, weight]
  omega

theorem representatives (x y x' y' : Term) (e : x ≃ₛ x') (f : y ≃ₛ y') :
    Tells (PairOf x y) ↔ Tells (PairOf x' y') := by
  rw [edge_chart,edge_chart, (weight_iff _ _).mp e,(weight_iff _ _).mp f]

end Splitting
