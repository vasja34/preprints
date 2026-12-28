module

public import HiddenSigns.Board

@[expose] public section
noncomputable section
namespace HiddenSigns


def parity : List Bool → ℝ
  | [] => 1
  | b :: bs => (if b then -1 else 1) * parity bs

def flip : List Bool → List Bool → List Bool
  | a :: u, b :: v => (a ^^ b) :: flip u v
  | _, _ => []

theorem flip_involution (u v : List Bool) (n : u.length = v.length) :
    flip u (flip u v) = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [flip]
  | cons a u ih =>
    cases v with
    | nil => simp at n
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at n
      cases a <;> cases b <;> simp [flip,ih v n]

theorem parity_flip (u v : List Bool) (n : u.length = v.length) :
    parity (flip u v) = parity u * parity v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [flip,parity]
  | cons a u ih =>
    cases v with
    | nil => simp at n
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at n
      cases a <;> cases b <;> simp [flip,parity,ih v n]

theorem selector_word (u v : List Bool) (n : u.length = v.length)
    (e : parity v = 1) : parity (flip u v) = parity u := by
  rw [parity_flip u v n,e,mul_one]

def maskMass (m : ℕ) (x : ℝ) (u : List Bool) := (1 + x*parity u) / 2^m

theorem word_probability (m : ℕ) (x : ℝ) (u : List Bool) :
    maskMass m x u / 2^m = (1+x*parity u)/2^(2*m) := by
  unfold maskMass
  rw [two_mul,pow_add]
  field_simp

theorem delete_one (m : ℕ) (x : ℝ) (u : List Bool) :
    maskMass (m+1) x (true::u) + maskMass (m+1) x (false::u) = 1/2^m := by
  simp only [maskMass,parity,pow_succ,ite_true, Bool.false_eq_true,ite_false]
  field_simp
  ring

end HiddenSigns
