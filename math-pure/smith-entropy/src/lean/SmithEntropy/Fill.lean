module

public import SmithEntropy.Inventory
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section
noncomputable section

/-! One prime. Keep every positive rounded layer and spend any remaining units by extending the longest factor. -/

namespace SmithEntropy.Escape

open Finset
def demand (f : ℕ → ℕ) (k : ℕ) := ∑ j ∈ range k, max 1 (f j)
def fill (f : ℕ → ℕ) (m k : ℕ) :=
  if demand f (k+1) ≤ m then max 1 (f k) else 0

variable {f : ℕ → ℕ} {m : ℕ}

theorem demand_mono (f : ℕ → ℕ) : Monotone (demand f) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros;simp)

theorem demand_ge (f : ℕ → ℕ) (k : ℕ) : k ≤ demand f k := by
  simpa [demand] using sum_le_sum (s:=range k) (fun i _ => le_max_left 1 (f i))

theorem fill_down (down : Antitone f) (m : ℕ) : Antitone (fill f m) := by
  intro i k le
  rw [fill,fill]
  split
  · rename_i h
    rw [ite_eq_left ((demand_mono f (Nat.succ_le_succ le)).trans h)]
    exact max_le_max le_rfl (down le)
  · exact Nat.zero_le _

theorem keep (down : Antitone f) (bound : ∀ k, ∑ j ∈ range k, f j ≤ m)
    {k : ℕ} (h : 0 < f k) : demand f (k+1) ≤ m := by
  apply le_trans _ (bound (k+1))
  apply sum_le_sum
  intro i hi
  exact max_le (h.trans_le (down (Nat.le_of_lt_succ (mem_range.mp hi)))) le_rfl

theorem close (down : Antitone f) (bound : ∀ k, ∑ j ∈ range k, f j ≤ m) (k : ℕ) :
    f k ≤ fill f m k ∧ fill f m k ≤ max 1 (f k) := by
  unfold fill
  split
  · exact ⟨le_max_right _ _,le_rfl⟩
  · rename_i no
    exact ⟨(Nat.eq_zero_of_not_pos (fun h => no (keep down bound h))).le,Nat.zero_le _⟩

theorem cumulative (down : Antitone f) (bound : ∀ k, ∑ j ∈ range k, f j ≤ m) (k : ℕ) :
    ∑ j ∈ range k, fill f m j = min m (demand f k) := by
  induction k with
  | zero => simp [demand]
  | succ k ih =>
    have e : demand f (k+1) = demand f k + max 1 (f k) := sum_range_succ _ _
    rw [sum_range_succ,ih,fill]
    split
    · omega
    · rename_i no
      have z := Nat.eq_zero_of_not_pos (fun h => no (keep down bound h))
      omega

theorem eventually_empty (f : ℕ → ℕ) (m k : ℕ) (h : m ≤ k) : fill f m k = 0 :=
  ite_eq_right (by have := demand_ge f (k+1);omega)

theorem complete (down : Antitone f) (bound : ∀ k, ∑ j ∈ range k, f j ≤ m) :
    ∑ j ∈ range m, fill f m j = m := by
  rw [cumulative down bound,min_eq_left (demand_ge f _)]

theorem rounded_budget {N : ℕ} {c : ℕ → ℝ} {L : ℝ}
    (hc : ∀ k, 0 ≤ c k) (h : ∀ k, ∑ j ∈ range k, c j ≤ L) (k : ℕ) :
    ∑ j ∈ range k, ⌊(N:ℝ) * c j⌋₊ ≤ ⌊(N:ℝ) * L⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h k) (Nat.cast_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hc i))

theorem rounded_down {N : ℕ} {c : ℕ → ℝ} (h : Antitone c) :
    Antitone (fun i => ⌊(N:ℝ) * c i⌋₊) :=
  fun _ _ e => Nat.floor_mono (mul_le_mul_of_nonneg_left (h e) (Nat.cast_nonneg _))

theorem rounding_error {N v : ℕ} {x : ℝ} (n : 0 < N) (a : 0 ≤ x)
    (lower : ⌊(N:ℝ)*x⌋₊ ≤ v) (upper : v ≤ max 1 ⌊(N:ℝ)*x⌋₊) :
    |(v:ℝ)/N - x| ≤ 1/N := by
  have h : (0:ℝ) < N := by exact_mod_cast n
  have z := Nat.floor_le (mul_nonneg h.le a)
  have q := Nat.lt_floor_add_one ((N:ℝ)*x)
  have l : (↑⌊(N:ℝ)*x⌋₊ : ℝ) ≤ v := by exact_mod_cast lower
  have u : (v:ℝ) ≤ ↑⌊(N:ℝ)*x⌋₊ + (1:ℝ) := by exact_mod_cast (show v ≤ _ + 1 from
    (show v ≤ ⌊(N:ℝ)*x⌋₊ + 1 by omega))
  rw [abs_le]
  constructor <;> field_simp <;> linarith
end SmithEntropy.Escape
