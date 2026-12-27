module

public import History.Observation
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Nested positive flags. The entries are weights per ordered atom.
The first letter denotes the state of X, the second Y, the third Z.
Only the three coordinate marks are encoded here, never the reference. -/
namespace History
noncomputable section

inductive Level where
  | outside | middle | high
  deriving DecidableEq, Fintype
open Level

theorem sum_levels (f : Level → ℝ) :
    ∑ i, f i = f outside + f middle + f high := by
  have h : (Finset.univ : Finset Level) = {outside, middle, high} := by decide
  rw [h]
  simp [add_assoc]

def marginal (p : ℝ) : Level → ℝ
  | outside => 1/2
  | middle => 1/2 - p
  | high => p

def central : Level → Bool
  | outside => false
  | _ => true

def present (raised : Bool) (l : Level) : Bool :=
  if raised then decide (l = high) else central l

def sizeAt (p : ℝ) (raised : Bool) : ℝ := if raised then p else 1/2

structure Weights where
  ooo : ℝ
  oom : ℝ
  ooh : ℝ
  omm : ℝ
  omh : ℝ
  ohh : ℝ
  mmm : ℝ
  mmh : ℝ
  mhh : ℝ
  hhh : ℝ

def atom (w : Weights) : Level → Level → Level → ℝ
  | outside, outside, outside => w.ooo
  | outside, outside, middle | outside, middle, outside | middle, outside, outside => w.oom
  | outside, outside, high | outside, high, outside | high, outside, outside => w.ooh
  | outside, middle, middle | middle, outside, middle | middle, middle, outside => w.omm
  | outside, middle, high | outside, high, middle | middle, outside, high
  | middle, high, outside | high, outside, middle | high, middle, outside => w.omh
  | outside, high, high | high, outside, high | high, high, outside => w.ohh
  | middle, middle, middle => w.mmm
  | middle, middle, high | middle, high, middle | high, middle, middle => w.mmh
  | middle, high, high | high, middle, high | high, high, middle => w.mhh
  | high, high, high => w.hhh

theorem atom_symm (w : Weights) (i j k : Level) :
    atom w i j k = atom w j i k ∧ atom w i j k = atom w i k j := by
  cases i <;> cases j <;> cases k <;> exact ⟨rfl, rfl⟩

/-- A full specification of nonnegativity, the two-dimensional margins,
and both three-way intersections. -/
structure Joint (p t : ℝ) (w : Weights) : Prop where
  positive : ∀ i j k, 0 ≤ atom w i j k
  pair : ∀ i j, ∑ k, atom w i j k = marginal p i * marginal p j
  low : w.mmm + 3*w.mmh + 3*w.mhh + w.hhh = 1/6
  upper : w.hhh = t

def lowerWeights (p t : ℝ) : Weights :=
  let a := (p/2 - p^2)/3
  let c := (p^2 - t)/3
  ⟨1/12, 1/6-(p^2+a-c), p^2+a-c, 1/12-4*a, 2*a-c, 2*c, 1/6-p/2, a, c, t⟩

def upperWeights (p : ℝ) : Weights :=
  let r := 1/2-p
  ⟨1/12, r/4, p/4+1/24, r^2/2, p*r/2, p^2/2-1/24, r^3, p*r^2, p^2*r, p^3+1/24⟩

theorem atoms_positive (w : Weights)
    (h : 0 ≤ w.ooo ∧ 0 ≤ w.oom ∧ 0 ≤ w.ooh ∧ 0 ≤ w.omm ∧ 0 ≤ w.omh ∧
      0 ≤ w.ohh ∧ 0 ≤ w.mmm ∧ 0 ≤ w.mmh ∧ 0 ≤ w.mhh ∧ 0 ≤ w.hhh) :
    ∀ i j k, 0 ≤ atom w i j k := by
  obtain ⟨a,b,c,d,e,f,g,u,v,z⟩ := h
  intro i j k
  cases i <;> cases j <;> cases k <;> assumption

theorem lower_joint {p t : ℝ} (hp : 0 ≤ p) (small : p ≤ 1/3)
    (ht : 0 ≤ t) (cap : t ≤ p^2) : Joint p t (lowerWeights p t) := by
  constructor
  · apply atoms_positive
    have mul := mul_nonneg hp (show 0 ≤ 1/3-p by linarith)
    dsimp only [lowerWeights]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      nlinarith [sq_nonneg (1-4*p)]
  · intro i j
    rw [sum_levels]
    cases i <;> cases j <;> simp only [atom, lowerWeights, marginal] <;> ring
  · simp only [lowerWeights]
    ring
  · rfl

theorem upper_joint {p : ℝ} (large : 1/3 ≤ p) (half : p ≤ 1/2) :
    Joint p (p^3+1/24) (upperWeights p) := by
  constructor
  · apply atoms_positive
    have hp : 0 ≤ p := by linarith
    have diff : 0 ≤ 1/2 - p := by linarith
    have hh : 0 ≤ p^2/2-1/24 := by nlinarith
    dsimp only [upperWeights]
    refine ⟨?_,?_,?_,?_,?_,hh,?_,?_,?_,?_⟩ <;> positivity
  · intro i j
    rw [sum_levels]
    cases i <;> cases j <;> simp only [atom, upperWeights, marginal] <;> ring
  · simp only [upperWeights]
    ring
  · rfl

def residualCap (p : ℝ) := p^2 * (1-p)
def margin (p : ℝ) := max 0 (1/24 - residualCap p)
def extremum (p : ℝ) := min (p^2) (p^3 + 1/24)

theorem extreme_margin (p : ℝ) : 1/24 + p^3 - extremum p = margin p := by
  unfold extremum margin residualCap
  by_cases h : p^2 ≤ p^3 + 1/24
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (by linarith)]
    ring

theorem mass_law {p : ℝ} (hp : 0 ≤ p) (half : p ≤ 1/2) :
    ∃ w, Joint p (extremum p) w := by
  rcases le_total p (1/3) with small | large
  · exact ⟨_, lower_joint hp small (le_min (sq_nonneg _) (by positivity)) (min_le_left _ _)⟩
  · have big : p^3 + 1/24 ≤ p^2 := by
      have sq : 1/9 ≤ p^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left half (sq_nonneg p)]
    unfold extremum
    rw [min_eq_right big]
    exact ⟨_, upper_joint large half⟩

end
end History
