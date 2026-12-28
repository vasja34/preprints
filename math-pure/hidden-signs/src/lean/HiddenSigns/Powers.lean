module

public import HiddenSigns.Board

@[expose] public section
noncomputable section
namespace HiddenSigns


def Deck : ℕ → Type
  | 0 => Unit
  | n+1 => Cell × Deck n

instance cards : (n : ℕ) → Fintype (Deck n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI : Fintype (Deck n) := cards n
    inferInstanceAs (Fintype (Cell × Deck n))

theorem card_deck (n : ℕ) : Fintype.card (Deck n) = 9^n := by
  induction n with
  | zero =>
    change Fintype.card Unit = _
    simp
  | succ n ih =>
    change Fintype.card (Cell × Deck n) = _
    rw [Fintype.card_prod,ih,pow_succ,mul_comm]
    norm_num [Cell]

def sweep : (n : ℕ) → (Deck n → ℝ) → Deck n → ℝ
  | 0, f, _ => f ()
  | n+1, f, z => step (fun p => sweep n (fun v => f (p,v)) z.2) z.1

theorem total (n : ℕ) (f : Deck (n+1) → ℝ) :
    (∑ z, f z) = ∑ p : Cell, ∑ v : Deck n, f (p,v) := by
  change (∑ z : Cell × Deck n, f z) = _
  exact Fintype.sum_prod_type _

theorem sweep_bound (n : ℕ) (f : Deck (n+1) → ℝ)
    (h : ∀ z, f z = 1 ∨ f z = -1) :
    (∑ z, sweep (n+1) f z ^2) ≤ 8*9^n := by
  induction n with
  | zero =>
    rw [total]
    have q := step_sign (fun p => f (p,())) (fun p => h (p,()))
    change (∑ p : Cell, ∑ v : Unit, step (fun u => f (u,())) p ^2) ≤ _
    simpa
  | succ n ih =>
    rw [total, Finset.sum_comm]
    calc
      _ ≤ ∑ v : Deck (n+1), ∑ p : Cell, sweep (n+1) (fun w => f (p,w)) v ^2 :=
        Finset.sum_le_sum fun v _ => shrink (fun p => sweep (n+1) (fun w => f (p,w)) v)
      _ ≤ ∑ _ : Cell, 8* (9:ℝ)^n := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun p _ => ih (fun w => f (p,w)) (fun w => h (p,w))
      _ = _ := by simp [Cell]; ring


def bias (n : ℕ) (f g : Deck n → ℝ) : ℝ :=
  (3/4:ℝ)^n * ((∑ z, f z * sweep n g z) / 9^n)

theorem raw_bias (n : ℕ) (f g : Deck (n+1) → ℝ)
    (hf : ∀ z, f z = 1 ∨ f z = -1) (hg : ∀ z, g z = 1 ∨ g z = -1) :
    (∑ z, f z * sweep (n+1) g z) ≤ 8*9^n := by
  have r : 2*(∑ z, f z * sweep (n+1) g z) ≤
      (∑ _ : Deck n, (8:ℝ)) + (∑ z, sweep (n+1) g z ^2) := by
    rw [total, Finset.sum_comm, Finset.mul_sum, total, Finset.sum_comm (s := (Finset.univ : Finset Cell)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => step_pair (fun p => f (p,v))
      (fun p => sweep n (fun w => g (p,w)) v) (fun p => hf (p,v))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_deck,Nat.cast_pow,Nat.cast_ofNat] at r
  linarith [sweep_bound n g hg]

theorem bias_upper (n : ℕ) (f g : Deck (n+1) → ℝ)
    (hf : ∀ z, f z = 1 ∨ f z = -1) (hg : ∀ z, g z = 1 ∨ g z = -1) :
    bias (n+1) f g ≤ 8/9 * (3/4:ℝ)^(n+1) := by
  unfold bias
  rw [mul_comm (8/9:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  refine (raw_bias n f g hf hg).trans ?_
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem bias_lower (n : ℕ) (f g : Deck (n+1) → ℝ)
    (hf : ∀ z, f z = 1 ∨ f z = -1) (hg : ∀ z, g z = 1 ∨ g z = -1) :
    -(8/9 * (3/4:ℝ)^(n+1)) ≤ bias (n+1) f g := by
  have h := bias_upper n (fun v => -f v) g (by
    intro v
    rcases hf v with q|q <;> simp [q]) hg
  simp only [bias,neg_mul,Finset.sum_neg_distrib,neg_div,mul_neg] at h
  unfold bias
  linarith

def residue : (n : ℕ) → Deck n → Fin 3
  | 0, _ => 0
  | n+1, z => z.1.1 + residue n z.2

def mark (i : Fin 3) : ℝ := if i = 2 then -1 else 1

def strategy (n : ℕ) (t : Fin 3) (z : Deck n) := mark (residue n z + t)

theorem strategy_sign (n : ℕ) (t : Fin 3) (z : Deck n) :
    strategy n t z = 1 ∨ strategy n t z = -1 := by
  unfold strategy mark
  split <;> simp

theorem one_letter (r : Fin 3) (a : ℝ) (p : Cell) :
    step (fun c => mark (c.1+r) - a) p = mark (p.1+r)-1/3 := by
  unfold step hor vert
  fin_cases r <;> norm_num [mark] <;> ring

theorem witness (n : ℕ) (t : Fin 3) (z : Deck (n+1)) :
    sweep (n+1) (strategy (n+1) t) z = strategy (n+1) t z - 1/3 := by
  induction n generalizing t with
  | zero =>
    simpa [sweep,strategy,residue] using one_letter t 0 z.1
  | succ n ih =>
    change step (fun p => sweep (n+1) (fun w => strategy (n+2) t (p,w)) z.2) z.1 = _
    have eq (p : Cell) : (fun w : Deck (n+1) => strategy (n+2) t (p,w)) =
        strategy (n+1) (p.1+t) := by
      funext w
      simp only [strategy,residue]
      rw [add_comm p.1,add_assoc]
    have k : (fun p : Cell => sweep (n+1) (fun w => strategy (n+2) t (p,w)) z.2) =
        fun p : Cell => mark (p.1+(residue (n+1) z.2+t)) - 1/3 := by
      funext p
      rw [eq p, ih]
      unfold strategy
      rw [← add_assoc,add_comm (residue (n+1) z.2),add_assoc]
    rw [k,one_letter]
    unfold strategy
    rw [← add_assoc]
    rfl

theorem sum_hit (r : Fin 3) :
    (∑ p : Cell, mark (p.1+r) * (mark (p.1+r)-1/3)) = 8 := by
  fin_cases r <;> norm_num [Cell,Fintype.sum_prod_type,Fin.sum_univ_three,mark]

theorem optimum (n : ℕ) :
    bias (n+1) (strategy (n+1) 0) (strategy (n+1) 0) = 8/9*(3/4:ℝ)^(n+1) := by
  have t : (∑ z, strategy (n+1) 0 z * sweep (n+1) (strategy (n+1) 0) z) = 8*9^n := by
    rw [total, Finset.sum_comm]
    calc
      _ = ∑ _ : Deck n, (8:ℝ) := by
        apply Finset.sum_congr rfl
        intro v _
        refine Eq.trans ?_ (sum_hit (residue n v))
        apply Finset.sum_congr rfl
        intro p _
        rw [witness n 0 (p,v)]
        simp only [strategy,residue,add_zero]
      _ = _ := by simp [card_deck,mul_comm]
  unfold bias
  rw [t,mul_comm (8/9:ℝ)]
  congr 1
  rw [pow_succ, div_eq_div_iff (by positivity) (by norm_num)]
  ring
end HiddenSigns
