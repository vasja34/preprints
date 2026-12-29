module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

@[expose] public section

/- Integer cumulative arrays on the order-seven grid. The rational witness
   is represented by twice its cumulative array. Every grid rectangle counts. -/
namespace OrderSeven

abbrev Table := ℕ → ℕ → ℤ

def twice (i j : ℕ) : ℤ :=
  let rows : List (List ℤ) :=
    [[0,0,0,0,0,0,0,0],
     [0,0,1,1,2,2,2,2],
     [0,1,2,2,3,4,4,4],
     [0,1,2,3,4,5,6,6],
     [0,2,3,4,5,6,7,8],
     [0,2,3,5,6,8,9,10],
     [0,2,4,6,7,9,10,12],
     [0,2,4,6,8,10,12,14]]
  (rows[i]?.getD [])[j]?.getD 0

def lo (i j : ℕ) := twice i j / 2
def hi (i j : ℕ) := (twice i j + 1) / 2

def Margin (f : Table) (u : ℤ) : Prop :=
  ∀ i : ℕ, i ≤ 7 → f 0 i = 0 ∧ f i 0 = 0 ∧ f i 7 = u*i ∧ f 7 i = u*i

def Positive (f : Table) : Prop :=
  ∀ i j k l : ℕ, i ≤ j → j ≤ 7 → k ≤ l → l ≤ 7 →
    0 ≤ f i k + f j l - f i l - f j k

def Step (f : Table) (u : ℤ) : Prop :=
  ∀ i j : ℕ, i < 7 → j ≤ 7 →
    0 ≤ f (i+1) j - f i j ∧ f (i+1) j - f i j ≤ u ∧
    0 ≤ f j (i+1) - f j i ∧ f j (i+1) - f j i ≤ u

def IC2 (p q : Table) : Prop :=
  ∀ i j k l : ℕ, i ≤ j → j ≤ 7 → k ≤ l → l ≤ 7 →
    p i l + p j k ≤ q i k + p j l ∧
    p i l + p j k ≤ p i k + q j l ∧
    q i l + p j k ≤ q i k + q j l ∧
    p i l + q j k ≤ q i k + q j l

def Fits (f : Table) (u : ℤ) : Prop :=
  ∀ i j : ℕ, i ≤ 7 → j ≤ 7 → u * lo i j ≤ f i j ∧ f i j ≤ u * hi i j

theorem doubled_margins : Margin twice 2 := by
  intro i h
  interval_cases i <;> decide

theorem unit_cells (i j : ℕ) (h : i < 7) (g : j < 7) :
    0 ≤ twice i j + twice (i+1) (j+1) - twice i (j+1) - twice (i+1) j := by
  interval_cases i <;> interval_cases j <;> decide

theorem doubled_positive : Positive twice := by
  intro i j k l hij hj hkl hl
  induction j, hij using Nat.le_induction with
  | base => omega
  | succ b hb ih =>
    have strip : 0 ≤ twice b k + twice (b+1) l - twice b l - twice (b+1) k := by
      clear ih
      induction l, hkl using Nat.le_induction with
      | base => omega
      | succ a ha step =>
        have u := unit_cells b a (by omega) (by omega)
        have v := step (by omega)
        omega
    have w := ih (by omega)
    omega

theorem valid_endpoints :
    Margin lo 1 ∧ Margin hi 1 ∧ Step lo 1 ∧ Step hi 1 ∧
    (∀ i j : ℕ, i ≤ 7 → j ≤ 7 → 0 ≤ hi i j - lo i j ∧ hi i j - lo i j ≤ 1) := by
  have bound : Step twice 2 := by
    intro i j h g
    interval_cases i <;> interval_cases j <;> decide
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i h
    obtain ⟨a,b,c,d⟩ := doubled_margins i h
    unfold lo
    omega
  · intro i h
    obtain ⟨a,b,c,d⟩ := doubled_margins i h
    unfold hi
    omega
  · intro i j h g
    have s := bound i j h g
    unfold lo
    omega
  · intro i j h g
    have s := bound i j h g
    unfold hi
    omega
  · intro i j _ _
    unfold hi lo
    omega

theorem all_ic2 : IC2 lo hi := by
  intro i j k l a b c d
  have s := doubled_positive i j k l a b c d
  unfold hi lo
  omega

theorem feasible : Margin twice 2 ∧ Positive twice ∧ Fits twice 2 := by
  refine ⟨doubled_margins, doubled_positive, ?_⟩
  intro i j _ _
  unfold hi lo
  omega

theorem forced (f : Table) (u : ℤ) (hf : Positive f) (clip : Fits f u) :
    2*f 3 3 = 3*u := by
  have pinned (i j : ℕ) (v : ℤ) (a : i ≤ 7) (b : j ≤ 7) (c : lo i j = v) (d : hi i j = v) :
      f i j = u*v := by
    have e := clip i j a b
    rw [c,d] at e
    exact le_antisymm e.2 e.1
  have r11 := pinned 1 1 0 (by decide) (by decide) (by decide) (by decide)
  have r14 := pinned 1 4 1 (by decide) (by decide) (by decide) (by decide)
  have r22 := pinned 2 2 1 (by decide) (by decide) (by decide) (by decide)
  have r23 := pinned 2 3 1 (by decide) (by decide) (by decide) (by decide)
  have r32 := pinned 3 2 1 (by decide) (by decide) (by decide) (by decide)
  have r34 := pinned 3 4 2 (by decide) (by decide) (by decide) (by decide)
  have r41 := pinned 4 1 1 (by decide) (by decide) (by decide) (by decide)
  have r43 := pinned 4 3 2 (by decide) (by decide) (by decide) (by decide)
  have r36 := pinned 3 6 3 (by decide) (by decide) (by decide) (by decide)
  have r45 := pinned 4 5 3 (by decide) (by decide) (by decide) (by decide)
  have r54 := pinned 5 4 3 (by decide) (by decide) (by decide) (by decide)
  have r55 := pinned 5 5 4 (by decide) (by decide) (by decide) (by decide)
  have r63 := pinned 6 3 3 (by decide) (by decide) (by decide) (by decide)
  have r66 := pinned 6 6 5 (by decide) (by decide) (by decide) (by decide)
  apply le_antisymm
  · linarith [hf 1 2 1 2 (by decide) (by decide) (by decide) (by decide),
      hf 1 2 2 3 (by decide) (by decide) (by decide) (by decide),
      hf 1 2 3 4 (by decide) (by decide) (by decide) (by decide),
      hf 2 3 1 2 (by decide) (by decide) (by decide) (by decide),
      hf 2 3 3 4 (by decide) (by decide) (by decide) (by decide),
      hf 3 4 1 2 (by decide) (by decide) (by decide) (by decide),
      hf 3 4 2 3 (by decide) (by decide) (by decide) (by decide)]
  · linarith [hf 3 4 3 4 (by decide) (by decide) (by decide) (by decide),
      hf 3 4 4 5 (by decide) (by decide) (by decide) (by decide),
      hf 3 4 5 6 (by decide) (by decide) (by decide) (by decide),
      hf 4 5 3 4 (by decide) (by decide) (by decide) (by decide),
      hf 4 5 5 6 (by decide) (by decide) (by decide) (by decide),
      hf 5 6 3 4 (by decide) (by decide) (by decide) (by decide),
      hf 5 6 4 5 (by decide) (by decide) (by decide) (by decide),
      hf 5 6 5 6 (by decide) (by decide) (by decide) (by decide)]

theorem even_scale (f : Table) (u : ℤ) (hf : Positive f) (clip : Fits f u) :
    2 ∣ u := by
  have h := forced f u hf clip
  omega

theorem no_integer : ¬ ∃ f : Table, Positive f ∧ Fits f 1 := by
  rintro ⟨f,h,g⟩
  have c := even_scale f 1 h g
  omega


theorem exact_scales (u : ℤ) (hu : 0 ≤ u) :
    (∃ f : Table, Margin f u ∧ Positive f ∧ Fits f u) ↔ 2 ∣ u := by
  constructor
  · rintro ⟨f, _, pos, bound⟩
    exact even_scale f u pos bound
  · rintro ⟨k, hk⟩
    have kn : 0 ≤ k := by omega
    refine ⟨fun i j => k*twice i j, ?_, ?_, ?_⟩
    · intro i h
      obtain ⟨a,b,c,d⟩ := doubled_margins i h
      dsimp only
      rw [a,b,c,d,hk]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · intro i j r s a b c d
      have p := mul_nonneg kn (doubled_positive i j r s a b c d)
      linarith
    · intro i j a b
      obtain ⟨p,q⟩ := feasible.2.2 i j a b
      rw [hk]
      constructor
      · linarith [mul_le_mul_of_nonneg_left p kn]
      · linarith [mul_le_mul_of_nonneg_left q kn]
end OrderSeven
