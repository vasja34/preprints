module

public import FourChannels.SwapCost

@[expose] public section
noncomputable section

namespace FourChannels
open Equiv

def depth (d : ℕ) : ℕ := if d = 2 then 3 else 2

def count (d : ℕ) : ℕ := if d = 2 then 8 else d*d

theorem count_eq (d : ℕ) : count d = d ^ depth d := by
  by_cases h : d = 2
  · subst d; decide
  · simp [count,depth,h,sq]

instance count_neZero (d : ℕ) [NeZero d] : NeZero (count d) := by
  rw [count_eq]
  infer_instance

/-- The first coordinate is the most significant digit. -/
def label : (d : ℕ) → Word (Fin d) (depth d) ≃ Fin (count d)
  | 0 => (finTwoArrowEquiv _).trans finProdFinEquiv
  | 1 => (finTwoArrowEquiv _).trans finProdFinEquiv
  | 2 => (triple _).trans bitLabel
  | _+3 => (finTwoArrowEquiv _).trans finProdFinEquiv

theorem label_square (n : ℕ) (w : Word (Fin (n+3)) 2) :
    (label (n+3) w).val = (n+3) * (w 0).val + (w 1).val := Nat.add_comm _ _

theorem label_cube (w : Word Bit 3) :
    (label 2 w).val = 4*(w 0).val + 2*(w 1).val + (w 2).val :=
  bit_label (w 0) (w 1) (w 2)

def tick (d : ℕ) [NeZero d] : Perm (Word (Fin d) (depth d)) := successor (label d)

variable {d : ℕ} [NeZero d] {T : Table (Fin d)} {δ ε : ℝ}

theorem tick_number (w : Word (Fin d) (depth d)) :
    label d (tick d w) = label d w + 1 := successor_label _ _

theorem tick_orbit (u v : Word (Fin d) (depth d)) :
    ∃ n : ℕ, n < d ^ depth d ∧ (tick d ^ n) u = v := by
  rw [← count_eq]
  exact single_orbit (label d) u v

def Passes (T : Table (Fin d)) : Prop := Covariant (power T (depth d)) (tick d)

def ErrorAtTick (T : Table (Fin d)) (δ : ℝ) : Prop :=
  Defect (power T (depth d)) (tick d) δ

def loss (d : ℕ) : ℝ := if d = 2 then 140 else (d : ℝ)^8-1

def AllPatterns (T : Table (Fin d)) (ε : ℝ) : Prop :=
  PatternError (power T (depth d)) ε

theorem defect_congr {V W : Type} (U : Table V) (S : Table W) (e : V ≃ W)
    (h : ∀ x, U x = S (x.map e)) (p : Perm W) :
    Defect U (e.symm.permCongr p) δ ↔ Defect S p δ := by
  constructor
  · intro H x
    simpa [h,Equiv.permCongr_apply] using (H (x.map e.symm))
  · intro H x
    simpa [h,Equiv.permCongr_apply] using (H (x.map e))

theorem pattern_congr {V W : Type} (U : Table V) (S : Table W) (e : V ≃ W)
    (h : ∀ x, U x = S (x.map e)) : PatternError U ε ↔ PatternError S ε := by
  constructor
  · intro H x y he
    have v : Same (x.map e.symm) (y.map e.symm) := by simpa [Same,Quad.map] using he
    simpa [h] using H _ _ v
  · intro H x y he
    have v : Same (x.map e) (y.map e) := by simpa [Same,Quad.map] using he
    rw [h,h]
    exact H _ _ v

theorem tick_square {n : ℕ} {S : Table (Fin (n+3))} :
    ErrorAtTick S δ ↔ Defect (square S) (gridShift (n+3)) δ :=
  defect_congr _ _ (finTwoArrowEquiv _) (power_two S) (gridShift (n+3))

theorem tick_cube {S : Table Bit} :
    ErrorAtTick S δ ↔ Defect (cube S) bitShift δ :=
  defect_congr _ _ (triple _) (power_three S) bitShift

omit [NeZero d] in
theorem patterns_square {n : ℕ} {S : Table (Fin (n+3))} :
    AllPatterns S ε ↔ PatternError (square S) ε :=
  pattern_congr _ _ (finTwoArrowEquiv _) (power_two S)

theorem patterns_cube {S : Table Bit} :
    AllPatterns S ε ↔ PatternError (cube S) ε :=
  pattern_congr _ _ (triple _) (power_three S)

theorem from_tick (hd : 2 ≤ d) (hδ : 0 ≤ δ) (h : ErrorAtTick T δ) :
    AllPatterns T (loss d * δ) := by
  rcases d with _|(_|(_|n))
  · omega
  · omega
  · exact patterns_cube.mpr (bit_error hδ (tick_cube.mp h))
  · apply patterns_square.mpr
    rw [loss,ite_eq_right (by omega)]
    exact grid_error (by omega) hδ (tick_square.mp h)

end FourChannels
