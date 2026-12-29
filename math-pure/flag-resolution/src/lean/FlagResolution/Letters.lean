module

public import FlagResolution.Thirds
public import Mathlib.Tactic.DeriveFintype

/-! # The affine forms controlling clipping on a finite set -/

@[expose] public section
noncomputable section
namespace FlagResolution.Cells
open Set Filter Topology

/-- Twice a fraction. The two constants supply the zero cut and a missing label. -/
inductive Letter (ι : Type)
  | single (i : ι)
  | reflected (i : ι)
  | middle
  | whole
  deriving Fintype

variable {ι : Type}
abbrev Vec (ι : Type) := ι → ℝ

def Letter.atV : Letter ι → Vec ι → ℝ
  | .single i, x => x i
  | .reflected i, x => 2-x i
  | .middle, _ => 1
  | .whole, _ => 2

@[fun_prop] theorem continuous_val (a : Letter ι) : Continuous a.atV := by
  cases a <;> unfold Letter.atV <;> fun_prop

theorem segment (a : Letter ι) (x y : Vec ι) {u v : ℝ} (e : u+v=1) :
    a.atV (u • x + v • y) = u*a.atV x + v*a.atV y := by
  cases a <;> simp only [Letter.atV,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> linarith

def residual (k : ℕ) (x : Vec ι) (z : ι → ℤ) : Vec ι :=
  fun i => k*x i-z i

theorem letter_move (a : Letter ι) (x : Vec ι) (k : ℕ) (z : ι → ℤ)
    (h : ∀ i, |k*x i-z i| < 1/3) :
    ∃ d : ℤ, |k*a.atV x-d| < 1/3 ∧
      ∀ t : ℝ, a.atV (x+t • residual k x z) = a.atV x + t*(k*a.atV x-d) := by
  cases a with
  | single i => exact ⟨z i,h i,fun _ => rfl⟩
  | reflected i =>
    refine ⟨2*k-z i,?_,?_⟩
    · simp only [Letter.atV,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
      rw [show (k:ℝ)*(2-x i)-(2*k-z i) = -((k:ℝ)*x i-z i) by ring,abs_neg]
      exact h _
    · intro t
      simp only [Letter.atV,Pi.add_apply,Pi.smul_apply,smul_eq_mul,residual]
      push_cast
      ring
  | middle => exact ⟨k,by norm_num [Letter.atV],by simp [Letter.atV]⟩
  | whole => exact ⟨2*k,by norm_num [Letter.atV,mul_comm],by simp [Letter.atV,mul_comm]⟩

abbrev Form (ι : Type) := Letter ι × Letter ι × Letter ι
def level (q : Form ι) (x : Vec ι) := q.1.atV x+q.2.1.atV x+q.2.2.atV x-4

@[fun_prop] theorem continuous_level (q : Form ι) : Continuous (level q) := by
  unfold level
  fun_prop

theorem linearity (q : Form ι) (x y : Vec ι) {u v : ℝ} (e : u+v=1) :
    level q (u • x + v • y) = u*level q x + v*level q y := by
  simp only [level,segment _ _ _ e]
  linarith

theorem active (q : Form ι) (x : Vec ι) (k : ℕ) (z : ι → ℤ)
    (h : ∀ i, |k*x i-z i| < 1/3) (e : level q x = 0) (t : ℝ) :
    level q (x+t • residual k x z) = 0 := by
  obtain ⟨a,i,u⟩ := letter_move q.1 x k z h
  obtain ⟨b,j,v⟩ := letter_move q.2.1 x k z h
  obtain ⟨c,l,w⟩ := letter_move q.2.2 x k z h
  unfold level at *
  have m := congrArg ((k:ℝ)*·) e
  have r : |((a+b+c-4*k:ℤ):ℝ)| < 1 := by
    push_cast
    rw [abs_lt] at i j l ⊢
    constructor <;> linarith
  have l' : |a+b+c-4*(k:ℤ)| < 1 := by exact_mod_cast r
  rw [abs_lt] at l'
  have g : a+b+c-4*(k:ℤ) = 0 := by omega
  have d : (a:ℝ)+b+c-4*k = 0 := by exact_mod_cast g
  rw [u,v,w]
  linarith [congrArg (t*·) d,congrArg (t*·) m]

end FlagResolution.Cells
