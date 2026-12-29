module

public import CommonBounds.Global

/-! # A sequence of alternating tests for a single value, with observation error -/

@[expose] public section
noncomputable section
namespace CommonBounds

def nextSlope (p q m : ℝ) := (q^2-p^2+(p-q^2)*m)/(q-p^2)
def chainSlope (h : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => nextSlope (n*h) ((↑(n+1 : ℕ):ℝ)*h) (chainSlope h n)
def chainValue (h : ℝ) (n : ℕ) :=
  (n*h)^2-(n*h-(n*h)^2)*chainSlope h n

/-- Peel off the last contact, then exchange the two coordinates. -/
def Contacts (h ε : ℝ) : ℕ → Sheet → Prop
  | 0, _ => True
  | n+1, B =>
    let q := (↑(n+1 : ℕ):ℝ)*h
    q^2 ≤ B q (q^2)+ε ∧ Contacts h ε n (transposeSheet B)

def Kept (B : Sheet) (q m ε : ℝ) : Prop :=
  ∀ ⦃z⦄, q^2 ≤ z → z ≤ q → q^2-(q-z)*m ≤ B z (q^2)+ε

variable {p q h m ε : ℝ} {n : ℕ} {B : Sheet}

theorem new_line (i : 0 ≤ p) (j : p < q) (l : q ≤ 1/2) :
    nextSlope p q m * (q-p^2) = q^2-p^2+(p-q^2)*m := by
  have v : p^2 < q := by nlinarith
  exact div_mul_cancel₀ _ (sub_pos.mpr v).ne'

theorem chord_step (b : Shaped B) (i : 0 ≤ p) (j : p < q) (l : q ≤ 1/2)
    (a : p^2-(p-q^2)*m ≤ B (p^2) (q^2)+ε) (e : q^2 ≤ B q (q^2)+ε) :
    Kept B q (nextSlope p q m) ε := by
  intro z v w
  have d : p^2 ≤ z := (pow_le_pow_left₀ i j.le 2).trans v
  have t := b.bend.1 (sq_nonneg q) (by nlinarith : q^2 ≤ 1) (sq_nonneg p)
    d w (by linarith)
  unfold Chord at t
  apply le_of_mul_le_mul_left _ (show 0 < q-p^2 by nlinarith)
  linarith only [t,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr w),
    mul_le_mul_of_nonneg_left e (sub_nonneg.mpr d),
    congrArg (fun s => (q-z)*s) (new_line (m:=m) i j l)]

theorem contacts_step (g : 0 < h) (l : ↑(n+1:ℕ)*h ≤ 1/2) :
    0 ≤ n*h ∧ n*h < ↑(n+1:ℕ)*h ∧ (n=0 ∨ (↑(n+1:ℕ)*h)^2 ≤ n*h) := by
  rw [Nat.cast_add_one] at l ⊢
  refine ⟨by positivity,by linarith,?_⟩
  rcases n.eq_zero_or_pos with e|e
  · exact .inl e
  right
  have m : (1:ℝ) ≤ n := by exact_mod_cast e
  have u : 0 ≤ ((n:ℝ)+1)*h := by positivity
  linarith only [mul_le_mul_of_nonneg_left l u,mul_le_mul_of_nonneg_right m g.le]

theorem retained (g : 0 < h) (l : n*h ≤ 1/2) (v : 0 ≤ ε)
    (b : Shaped B) (c : Contacts h ε n B) : Kept B (n*h) (chainSlope h n) ε := by
  induction n generalizing B with
  | zero =>
    intro z zl zr
    rw [chainSlope,Nat.cast_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    have u : z = 0 := by norm_num at *; linarith
    rw [u,b.zeroRight zero_pt,zero_add]
    exact v
  | succ n ih =>
    obtain ⟨i,j,d⟩ := contacts_step g l
    rw [Contacts] at c
    rw [chainSlope]
    apply chord_step b i j l _ c.1
    rcases d with e|e
    · subst n
      rw [chainSlope,Nat.cast_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
      have s : (↑(0+1:ℕ)*h)^2 ≤ 1 := by norm_num at l ⊢; rw [abs_of_pos g]; linarith
      rw [b.zeroLeft ⟨sq_nonneg _,s⟩,zero_add]
      exact v
    exact ih (j.le.trans l) b.flip c.2 (pow_le_pow_left₀ i j.le 2) e

theorem run_floor (g : 0 < h) (l : n*h ≤ 1/2) (v : 0 ≤ ε)
    (b : Shaped B) (c : Contacts h ε n B) : chainValue h n ≤ B ((n*h)^2) ((n*h)^2)+ε := by
  have t : 0 ≤ (n:ℝ)*h := by positivity
  exact retained g l v b c le_rfl (by nlinarith)

theorem all_contacts (g : 0 < h) (l : n*h ≤ 1/2)
    (b : Covers (BelowDiag squareCeiling) B) : Contacts h 0 n B := by
  induction n generalizing B with
  | zero => trivial
  | succ n ih =>
    obtain ⟨i,j,_⟩ := contacts_step g l
    rw [Contacts]
    refine ⟨?_,ih (j.le.trans l) (fun _ f _ _ a d => b f.flip d a)⟩
    let s := (↑(n+1:ℕ):ℝ)*h
    have t : 0 < s := i.trans_lt j
    have a : s^2 ≤ 1/4 := by change s ≤ 1/2 at l; nlinarith
    have u := (quad_gate.meets b (sq_nonneg s) (by linarith)).2
    rw [quadraticContact,ite_eq_left a,Real.sqrt_sq t.le] at u
    exact u.trans (le_add_of_nonneg_right le_rfl)

def localDefect (p m : ℝ) := m-(p-p^2/3)

theorem defect_identity (i : 0 ≤ p) (j : p < q) (l : q ≤ 1/2) (m : ℝ) :
    localDefect q (nextSlope p q m)*(q-p^2) =
    (p-q^2)*localDefect p m+(q-p)^3/3 := by
  unfold localDefect
  rw [sub_mul,new_line i j l]
  ring

theorem defect_range (g : 0 < h) (l : n*h ≤ 1/2) :
    0 ≤ localDefect (n*h) (chainSlope h n) ∧
    localDefect (n*h) (chainSlope h n) ≤ h^2/3 := by
  induction n with
  | zero => simp only [localDefect,chainSlope,Nat.cast_zero,zero_mul]; constructor <;> nlinarith
  | succ n ih =>
    obtain ⟨i,j,d⟩ := contacts_step g l
    let u := (n:ℝ)*h
    let v := (↑(n+1:ℕ):ℝ)*h
    have pv : 0 < v-u^2 := by unfold u v; nlinarith
    have e : v-u = h := by unfold u v; rw [Nat.cast_add_one];ring
    have t := defect_identity i j l (chainSlope h n)
    rw [e] at t
    rw [chainSlope]
    have a : 0 ≤ (u-v^2)*localDefect u (chainSlope h n) ∧
        (u-v^2)*localDefect u (chainSlope h n) ≤ (v-u^2-h)*(h^2/3) := by
      have w : 0 ≤ v-u^2-h := by
        change u < v at j
        change v ≤ 1/2 at l
        change 0 ≤ u at i
        nlinarith
      rcases d with z|z
      · subst n
        have r : localDefect u (chainSlope h 0) = 0 := by simp [u,localDefect,chainSlope]
        rw [r,mul_zero]
        exact ⟨le_rfl,mul_nonneg w (by positivity)⟩
      have m := ih (j.le.trans l)
      exact ⟨mul_nonneg (sub_nonneg.mpr z) m.1,
        (mul_le_mul_of_nonneg_left m.2 (sub_nonneg.mpr z)).trans
          (mul_le_mul_of_nonneg_right (by change u-v^2 ≤ v-u^2-h; nlinarith) (by positivity))⟩
    constructor
    · apply nonneg_of_mul_nonneg_left _ pv
      rw [t]
      exact add_nonneg a.1 (by positivity)
    apply le_of_mul_le_mul_right _ pv
    rw [t]
    linarith only [a.2]

theorem global_at_cut (i : 0 ≤ q) (l : q ≤ 1/2) :
    quadraticBound (q^2) (q^2) = q^3*(4-q)/3 := by
  rw [global_square (sq_nonneg _) (by nlinarith),rootLevel,Real.sqrt_sq i]
  ring

theorem run_loss (g : 0 < h) (l : n*h ≤ 1/2) :
    0 ≤ quadraticBound ((n*h)^2) ((n*h)^2)-chainValue h n ∧
    quadraticBound ((n*h)^2) ((n*h)^2)-chainValue h n ≤ (n*h-(n*h)^2)*h^2/3 := by
  have i : 0 ≤ (n:ℝ)*h := by positivity
  have w : 0 ≤ (n:ℝ)*h-(n*h)^2 := by nlinarith
  have d := defect_range g l
  rw [global_at_cut i l,chainValue,show (n*h)^3*(4-n*h)/3-
    ((n*h)^2-(n*h-(n*h)^2)*chainSlope h n) =
    (n*h-(n*h)^2)*localDefect (n*h) (chainSlope h n) by unfold localDefect;ring]
  exact ⟨mul_nonneg w d.1,(mul_le_mul_of_nonneg_left d.2 w).trans_eq (by ring)⟩

end CommonBounds
