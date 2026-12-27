module

public import FieldView.Rank
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import FieldView.Normal

@[expose] public section

/-! The proof sees the marked coefficient question, in addition to the evaluations. -/
namespace FieldView
noncomputable section
open Real MeasureTheory Set Finset
variable {Q φ : ℝ → ℝ}
variable {E ι : Type*} [Lattice E] [BoundedOrder E] {r : Rank E}
variable {F : ι → ℝ → E} {H : ℝ → E}

structure Arms (r : Rank E) (Q φ : ℝ → ℝ) (F : ι → ℝ → E) (H : ℝ → E) : Prop where
  word : ∀ s, r.d (H s) = Q s
  outside : ∀ i t s, r.d (F i t) - r.d (F i t ⊓ H s) =
    ∫ x in Ioi t, φ x * Q (x - √2*s)

def joinRank (r : Rank E) (F : ι → ℝ → E) (S : Finset ι) (t : ℝ) :=
  r.d (S.sup fun i => F i t)

theorem tail_cover (n : Normal Q φ) (a : Arms r Q φ F H) (S : Finset ι) (t s : ℝ) :
    joinRank r F S t ≤ Q s + S.card * (Q (t-√2*s) * Q t) := by
  have h : ∀ i ∈ S, r.d (F i t) - r.d (F i t ⊓ H s) ≤ Q (t-√2*s) * Q t := by
    intro i _
    rw [a.outside]
    simpa only [add_sub_cancel] using shifted_loss n (√2*s) (t-√2*s)
  have b := cap r (fun i => F i t) (H s) S h
  rwa [a.word] at b

theorem hundred (n : Normal Q φ) (a : Arms r Q φ F H) (S : Finset ι)
    {t : ℝ} (hm : S.card = 101) (ht : Q t = 1/101)
    (low : 1/100 < Q (58/25)) (one : Q (4/5) < 212/1000)
    (two : Q (59/50) < 120/1000) : joinRank r F S t < 1/3 := by
  have v : 58/25 < t := lt_of_not_ge fun h => by linarith [n.anti h]
  have w : 59/50 ≤ t-√2*(4/5) := by
    have sq : √(2:ℝ) < 71/50 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    linarith
  have j := tail_cover n a S t (4/5)
  rw [ht, hm] at j
  norm_num at j
  linarith [n.anti w]


/-- The scalar comparator on a finite law of success counts. -/
def covered (k : ℕ) : ℝ := if k = 0 then 0 else 1

theorem point_bound (k : ℕ) :
    (k:ℝ) - k*((k:ℝ)-1)/2 ≤ covered k := by
  unfold covered
  split
  next h => simp [h]
  next h =>
    by_cases eq : k = 1
    · norm_num [eq]
    have m : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    nlinarith

theorem scalar_bound {α : Type*} (T : Finset α) (w : α → ℝ) (k : α → ℕ)
    (hw : ∀ x ∈ T, 0 ≤ w x)
    (e1 : ∑ x ∈ T, w x * k x = 1)
    (e2 : ∑ x ∈ T, w x * ((k x:ℝ)*((k x:ℝ)-1)) = 100/101) :
    51/101 ≤ ∑ x ∈ T, w x * covered (k x) := by
  have h := sum_le_sum (s := T) fun x hx =>
    mul_le_mul_of_nonneg_left (point_bound (k x)) (hw x hx)
  calc
    _ = (∑ x ∈ T, w x * (k x:ℝ)) -
        (∑ x ∈ T, w x * ((k x:ℝ)*((k x:ℝ)-1)))/2 := by rw [e1,e2]; norm_num
    _ = ∑ x ∈ T, w x * ((k x:ℝ) - k x*((k x:ℝ)-1)/2) := by
      rw [sum_div,← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ _ := h

theorem witness_bound (F₀ : ι → E) (Z : E) (S : Finset ι) {p : ℝ}
    (hz : r.d Z = p) (hp : 0 ≤ p) {ε : ℝ} (hε : S.card * ε ≤ 1/2)
    (loss : ∀ i ∈ S, r.d Z - r.d (F₀ i ⊓ Z) ≤ p * ε) :
    p/2 ≤ r.d (S.inf F₀) := by
  have h := floor_bound r F₀ Z S loss
  rw [hz] at h
  linarith [mul_le_mul_of_nonneg_left hε hp]

end
end FieldView
