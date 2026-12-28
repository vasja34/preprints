module

public import CycleBirths.Graphs

@[expose] public section
noncomputable section
namespace CycleBirths

open Finset

variable {α : Type*}

theorem erasure_order (A B : Set α) (h : A ⊆ B) :
    Bᶜ ⊆ Aᶜ := fun _ hb ha => hb (h ha)

theorem value_of_projection (a j : ℕ) (V : ℕ → ℝ)
    (first : 0 < a) (h : a ≤ j) (mono : Monotone V) :
    (if 0 < a ∧ a ≤ j then V a else 0) ≤ V j := by
  rw [ite_eq_left ⟨first,h⟩]
  exact mono h

def earned (V : ℕ → ℝ) (a : ℕ → ℕ) (j : ℕ) :=
  if a j ≤ j then V (a j) else 0

theorem after_first (V : ℕ → ℝ) (a : ℕ → ℕ) (hv : Monotone V) (ha : Antitone a)
    {j₀ j : ℕ} (paid : a j₀ ≤ j₀) (later : j₀ ≤ j) :
    earned V a j ≤ V j₀ := by
  have h := (ha later).trans paid
  unfold earned
  rw [ite_eq_left (h.trans later)]
  exact hv h

theorem schedule_ceiling (s : Finset ℕ) (V w : ℕ → ℝ) (a : ℕ → ℕ)
    (j₀ : ℕ) (hm : Monotone V) (ha : Antitone a) (paid : a j₀ ≤ j₀)
    (earlier : ∀ j ∈ s, j < j₀ → earned V a j = 0)
    (hw : ∀ j ∈ s, 0 ≤ w j) (v : 0 < V j₀)
    (duration : ∑ j ∈ s with j₀ ≤ j, w j = 1 / V j₀) :
    ∑ j ∈ s, w j * earned V a j ≤ 1 := by
  calc
    _ = ∑ j ∈ s with j₀ ≤ j, w j * earned V a j := by
      symm
      refine sum_subset (filter_subset _ _) fun j hj out => ?_
      have h : j < j₀ := lt_of_not_ge (fun he => out (mem_filter.mpr ⟨hj,he⟩))
      rw [earlier j hj h, mul_zero]
    _ ≤ ∑ j ∈ s with j₀ ≤ j, w j * V j₀ := by
      refine sum_le_sum fun j hj => ?_
      exact mul_le_mul_of_nonneg_left
        (after_first V a hm ha paid (mem_filter.mp hj).2) (hw j (mem_filter.mp hj).1)
    _ = 1 := by rw [← sum_mul, duration]; field_simp

theorem separate_optima (v M : ℝ) (hv : 0 < v) (hm : 0 < M) :
    v * (1/v - 1/(M*v)) = 1-1/M := by field_simp

theorem separate_upper (s : Finset ℕ) (best : ℝ) (term : ℕ → ℝ)
    (individual : ∀ i ∈ s, term i ≤ best) :
    ∑ j ∈ s, term j ≤ (s.card:ℝ) * best := by
  calc
    _ ≤ ∑ _j ∈ s, best := sum_le_sum individual
    _ = _ := by simp

theorem minors_bound (s : Finset ℕ) (a : ℕ → ℝ) (coefficient : ℕ → ℝ)
    (h : ∀ i ∈ s, |coefficient i| ≤ 1) :
    |∑ i ∈ s, coefficient i * a i| ≤ ∑ i ∈ s, |a i| := by
  apply (abs_sum_le_sum_abs _ s).trans
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h i hi)

end CycleBirths
