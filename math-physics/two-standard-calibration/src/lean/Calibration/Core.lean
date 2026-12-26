module
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section
namespace Calibration

def defect (C : ℝ → ℝ) (t : ℝ) := C t - C 0 - t

def legal (a : ℝ) (u : ℝ × ℝ) : Prop :=
  0 ≤ u.1 ∧ u.1 + u.2 ≤ 1 + a ∧ (u.2 = 1 ∨ u.2 = a)

def passes (C : ℝ → ℝ) (e : ℝ) (l : List (ℝ × ℝ)) : Prop :=
  ∀ u ∈ l, |defect C (u.1 + u.2) - defect C u.1| ≤ e

def causal (A : (ℝ → ℝ) → List (ℝ × ℝ)) : Prop :=
  ∀ C F i, (∀ u ∈ (A C).take i, F u.1 = C u.1 ∧ F (u.1+u.2) = C (u.1+u.2)) →
    (A F)[i]? = (A C)[i]?

theorem stable {A : (ℝ → ℝ) → List (ℝ × ℝ)} (h : causal A) (C F : ℝ → ℝ)
    (hh : ∀ u ∈ A C, F u.1 = C u.1 ∧ F (u.1+u.2) = C (u.1+u.2)) : A F = A C := by
  apply List.ext_getElem?
  exact fun i => h C F i fun u hu => hh u (List.mem_of_mem_take hu)

def plan (a : ℝ) (N : ℕ) (A : (ℝ → ℝ) → List (ℝ × ℝ)) : Prop :=
  causal A ∧ ∀ C, (A C).length ≤ N ∧ (∀ u ∈ A C, legal a u)

def cert (a : ℝ) (N : ℕ) (e b : ℝ) : Prop :=
  ∃ A, plan a N A ∧ ∀ C, Monotone C → passes C e (A C) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |defect C t| ≤ b

def bad (a : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ), 0 < q → ∀ p : ℤ, c ≤ q * |q * a - p|

def uniform (a : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N → ∀ e : ℝ, 0 ≤ e → e ≤ 1/2 →
    cert a N e (K * (1/(N:ℝ) + Real.sqrt e))

theorem weaken {a e b d : ℝ} {N : ℕ} (h : cert a N e b) (hb : b ≤ d) :
    cert a N e d := by
  obtain ⟨A, hA, hC⟩ := h
  exact ⟨A, hA, fun C m p t ht => (hC C m p t ht).trans hb⟩

theorem real_query (C : ℝ → ℝ) (s h : ℝ) :
    defect C (s+h) - defect C s = C (s+h) - C s - h := by
  unfold defect
  ring

end Calibration
