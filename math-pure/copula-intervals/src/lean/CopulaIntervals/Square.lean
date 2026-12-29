module

public import CopulaIntervals.Real
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace OrderSeven
open Prefix

/-- Only the two indicated prefixes can move. -/
noncomputable def face (u v : ℝ) (i j : ℕ) : ℝ :=
  if i = 2 ∧ j = 5 then 2-u else
  if i = 5 ∧ j = 2 then 2-v else half i j

def InSquare (f : Grid ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1/2 ∧ 0 ≤ v ∧ v ≤ 1/2 ∧
    ∀ i j, i ≤ 7 → j ≤ 7 → f i j = face u v i j

set_option maxHeartbeats 2000000 in
theorem square_necessary (f : Grid ℝ) (hf : RealCopula 7 f) (pins : Pins f) : InSquare f := by
  have r33 := pinned_value hf pins
  obtain ⟨r11,r14,r22,r23,r32,r34,r41,r43,r36,r45,r54,r55,r63,r66⟩ := pins
  have rmid : f 3 3 = 3/2 := by linarith only [r33]
  have w04 : f 0 4 = 0 := (hf.1 4 (by decide)).1
  have w05 : f 0 5 = 0 := (hf.1 5 (by decide)).1
  have w06 : f 0 6 = 0 := (hf.1 6 (by decide)).1
  have w07 : f 0 7 = 0 := (hf.1 7 (by decide)).1
  have w17 : f 1 7 = 1 := by
    have h := (hf.1 1 (by decide)).2.2.1
    norm_num at h
    exact h
  have w27 : f 2 7 = 2 := by
    have h := (hf.1 2 (by decide)).2.2.1
    norm_num at h
    exact h
  have w37 : f 3 7 = 3 := by
    have h := (hf.1 3 (by decide)).2.2.1
    norm_num at h
    exact h
  have w40 : f 4 0 = 0 := (hf.1 4 (by decide)).2.1
  have w50 : f 5 0 = 0 := (hf.1 5 (by decide)).2.1
  have w60 : f 6 0 = 0 := (hf.1 6 (by decide)).2.1
  have w70 : f 7 0 = 0 := (hf.1 7 (by decide)).2.1
  have w71 : f 7 1 = 1 := by
    have h := (hf.1 1 (by decide)).2.2.2
    norm_num at h
    exact h
  have w72 : f 7 2 = 2 := by
    have h := (hf.1 2 (by decide)).2.2.2
    norm_num at h
    exact h
  have w73 : f 7 3 = 3 := by
    have h := (hf.1 3 (by decide)).2.2.2
    norm_num at h
    exact h
  have x15 := hf.2 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
  rw [w04, w05] at x15
  have x16 := hf.2 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
  rw [w05, w06] at x16
  have x17 := hf.2 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
  rw [w06, w07, w17] at x17
  have x22 := hf.2 1 2 1 2 (by decide) (by decide) (by decide) (by decide)
  have x23 := hf.2 1 2 2 3 (by decide) (by decide) (by decide) (by decide)
  have x24 := hf.2 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have x26 := hf.2 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
  have x27 := hf.2 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
  rw [w17, w27] at x27
  have x32 := hf.2 2 3 1 2 (by decide) (by decide) (by decide) (by decide)
  have x34 := hf.2 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
  have x36 := hf.2 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
  have x37 := hf.2 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
  rw [w27, w37] at x37
  have x42 := hf.2 3 4 1 2 (by decide) (by decide) (by decide) (by decide)
  have x43 := hf.2 3 4 2 3 (by decide) (by decide) (by decide) (by decide)
  have x44 := hf.2 3 4 3 4 (by decide) (by decide) (by decide) (by decide)
  have x45 := hf.2 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
  have x46 := hf.2 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  have x51 := hf.2 4 5 0 1 (by decide) (by decide) (by decide) (by decide)
  rw [w40, w50] at x51
  have x54 := hf.2 4 5 3 4 (by decide) (by decide) (by decide) (by decide)
  have x56 := hf.2 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
  have x61 := hf.2 5 6 0 1 (by decide) (by decide) (by decide) (by decide)
  rw [w50, w60] at x61
  have x62 := hf.2 5 6 1 2 (by decide) (by decide) (by decide) (by decide)
  have x63 := hf.2 5 6 2 3 (by decide) (by decide) (by decide) (by decide)
  have x64 := hf.2 5 6 3 4 (by decide) (by decide) (by decide) (by decide)
  have x65 := hf.2 5 6 4 5 (by decide) (by decide) (by decide) (by decide)
  have x66 := hf.2 5 6 5 6 (by decide) (by decide) (by decide) (by decide)
  have x71 := hf.2 6 7 0 1 (by decide) (by decide) (by decide) (by decide)
  rw [w60, w70, w71] at x71
  have x72 := hf.2 6 7 1 2 (by decide) (by decide) (by decide) (by decide)
  rw [w71, w72] at x72
  have x73 := hf.2 6 7 2 3 (by decide) (by decide) (by decide) (by decide)
  rw [w72, w73] at x73
  have r12 : f 1 2 = 1/2 := le_antisymm
    (by linarith only [x22, x32, x42, x43, r11, r32, r41, r43, r33]) (by linarith only [x23, x24, x34, r14, r22, r23, r34, r33])
  have r13 : f 1 3 = 1/2 := le_antisymm
    (by linarith only [x22, x23, x32, x42, x43, r11, r22, r23, r32, r41, r43, r33]) (by linarith only [x24, x34, r14, r34, r33])
  have r15 : f 1 5 = 2/2 := le_antisymm
    (by linarith only [x16, x17]) (by linarith only [x15, r14])
  have r16 : f 1 6 = 2/2 := le_antisymm
    (by linarith only [x17]) (by linarith only [x15, x16, r14])
  have r21 : f 2 1 = 1/2 := le_antisymm
    (by linarith only [x22, x23, x24, x34, r11, r14, r23, r34, r33]) (by linarith only [x32, x42, x43, r22, r32, r41, r43, r33])
  have r24 : f 2 4 = 3/2 := le_antisymm
    (by linarith only [x34, r23, r34, r33]) (by linarith only [x22, x23, x24, x32, x42, x43, r11, r14, r22, r32, r41, r43, r33])
  have low25 : (3:ℝ)/2 ≤ f 2 5 := by linarith only [x36, x37, x44, x46, x54, x56, x64, x65, x66, r34, r36, r54, r55, r63, r66, r33]
  have high25 : f 2 5 ≤ 2 := by linarith only [x16, x17, x26, x27]
  have r26 : f 2 6 = 4/2 := le_antisymm
    (by linarith only [x17, x27]) (by linarith only [x37, r36])
  have r31 : f 3 1 = 1/2 := le_antisymm
    (by linarith only [x22, x23, x24, x32, x34, r11, r14, r22, r23, r32, r34, r33]) (by linarith only [x42, x43, r41, r43, r33])
  have r35 : f 3 5 = 5/2 := le_antisymm
    (by linarith only [x44, x45, r43, r45, r33]) (by linarith only [x44, x46, x54, x56, x64, x65, x66, r34, r36, r54, r55, r63, r66, r33])
  have r42 : f 4 2 = 3/2 := le_antisymm
    (by linarith only [x43, r32, r43, r33]) (by linarith only [x22, x23, x24, x32, x34, x42, r11, r14, r22, r23, r34, r41, r33])
  have r44 : f 4 4 = 5/2 := le_antisymm
    (by linarith only [x45, x46, x54, x56, x64, x65, x66, r34, r43, r36, r45, r54, r55, r63, r66]) (by linarith only [x44, r34, r43, r33])
  have r46 : f 4 6 = 7/2 := le_antisymm
    (by linarith only [x44, x54, x56, x64, x65, x66, r34, r45, r54, r55, r63, r66, r33]) (by linarith only [x44, x45, x46, r43, r36, r33])
  have r51 : f 5 1 = 2/2 := le_antisymm
    (by linarith only [x61, x71]) (by linarith only [x51, r41])
  have low52 : (3:ℝ)/2 ≤ f 5 2 := by linarith only [x44, x45, x46, x56, x63, x64, x65, x66, x73, r43, r36, r45, r55, r63, r66, r33]
  have high52 : f 5 2 ≤ 2 := by linarith only [x61, x62, x71, x72]
  have r53 : f 5 3 = 5/2 := le_antisymm
    (by linarith only [x44, x54, r34, r54, r33]) (by linarith only [x44, x45, x46, x56, x64, x65, x66, r43, r36, r45, r55, r63, r66, r33])
  have r56 : f 5 6 = 9/2 := le_antisymm
    (by linarith only [x44, x54, x64, x65, x66, r34, r54, r63, r66, r33]) (by linarith only [x44, x45, x46, x56, r43, r36, r45, r55, r33])
  have r61 : f 6 1 = 2/2 := le_antisymm
    (by linarith only [x71]) (by linarith only [x51, x61, r41])
  have r62 : f 6 2 = 4/2 := le_antisymm
    (by linarith only [x71, x72]) (by linarith only [x73, r63])
  have r64 : f 6 4 = 7/2 := le_antisymm
    (by linarith only [x44, x45, x46, x56, x65, x66, r43, r36, r45, r54, r55, r66, r33]) (by linarith only [x44, x54, x64, r34, r63, r33])
  have r65 : f 6 5 = 9/2 := le_antisymm
    (by linarith only [x44, x45, x46, x56, x66, r43, r36, r45, r66, r33]) (by linarith only [x44, x54, x64, x65, r34, r54, r55, r63, r33])

  refine ⟨2 - f 2 5, 2 - f 5 2, sub_nonneg.mpr high25, ?_, sub_nonneg.mpr high52, ?_, ?_⟩
  · linarith only [low25]
  · linarith only [low52]
  intro i j a b
  by_cases e : i = 0 ∨ j = 0 ∨ i = 7 ∨ j = 7
  · rcases e with e|e|e|e
    · subst i
      simpa [face] using (hf.1 j b).1.trans (half_is_copula.1 j b).1.symm
    · subst j
      simpa [face] using (hf.1 i a).2.1.trans (half_is_copula.1 i a).2.1.symm
    · subst i
      simpa [face] using (hf.1 j b).2.2.2.trans (half_is_copula.1 j b).2.2.2.symm
    · subst j
      simpa [face] using (hf.1 i a).2.2.1.trans (half_is_copula.1 i a).2.2.1.symm
  have c : 1 ≤ i := by omega
  have d : 1 ≤ j := by omega
  have l : i ≤ 6 := by omega
  have m : j ≤ 6 := by omega
  interval_cases i <;> interval_cases j
  · change f 1 1 = ((0 : ℤ) : ℝ)/2
    rw [r11]
    norm_num
  · change f 1 2 = ((1 : ℤ) : ℝ)/2
    rw [r12]
    norm_num
  · change f 1 3 = ((1 : ℤ) : ℝ)/2
    rw [r13]
    norm_num
  · change f 1 4 = ((2 : ℤ) : ℝ)/2
    rw [r14]
    norm_num
  · change f 1 5 = ((2 : ℤ) : ℝ)/2
    rw [r15]
    norm_num
  · change f 1 6 = ((2 : ℤ) : ℝ)/2
    rw [r16]
    norm_num
  · change f 2 1 = ((1 : ℤ) : ℝ)/2
    rw [r21]
    norm_num
  · change f 2 2 = ((2 : ℤ) : ℝ)/2
    rw [r22]
    norm_num
  · change f 2 3 = ((2 : ℤ) : ℝ)/2
    rw [r23]
    norm_num
  · change f 2 4 = ((3 : ℤ) : ℝ)/2
    rw [r24]
    norm_num
  · simp [face]
  · change f 2 6 = ((4 : ℤ) : ℝ)/2
    rw [r26]
    norm_num
  · change f 3 1 = ((1 : ℤ) : ℝ)/2
    rw [r31]
    norm_num
  · change f 3 2 = ((2 : ℤ) : ℝ)/2
    rw [r32]
    norm_num
  · exact rmid
  · change f 3 4 = ((4 : ℤ) : ℝ)/2
    rw [r34]
    norm_num
  · change f 3 5 = ((5 : ℤ) : ℝ)/2
    rw [r35]
    norm_num
  · change f 3 6 = ((6 : ℤ) : ℝ)/2
    rw [r36]
    norm_num
  · change f 4 1 = ((2 : ℤ) : ℝ)/2
    rw [r41]
    norm_num
  · change f 4 2 = ((3 : ℤ) : ℝ)/2
    rw [r42]
    norm_num
  · change f 4 3 = ((4 : ℤ) : ℝ)/2
    rw [r43]
    norm_num
  · change f 4 4 = ((5 : ℤ) : ℝ)/2
    rw [r44]
    norm_num
  · change f 4 5 = ((6 : ℤ) : ℝ)/2
    rw [r45]
    norm_num
  · change f 4 6 = ((7 : ℤ) : ℝ)/2
    rw [r46]
    norm_num
  · change f 5 1 = ((2 : ℤ) : ℝ)/2
    rw [r51]
    norm_num
  · simp [face]
  · change f 5 3 = ((5 : ℤ) : ℝ)/2
    rw [r53]
    norm_num
  · change f 5 4 = ((6 : ℤ) : ℝ)/2
    rw [r54]
    norm_num
  · change f 5 5 = ((8 : ℤ) : ℝ)/2
    rw [r55]
    norm_num
  · change f 5 6 = ((9 : ℤ) : ℝ)/2
    rw [r56]
    norm_num
  · change f 6 1 = ((2 : ℤ) : ℝ)/2
    rw [r61]
    norm_num
  · change f 6 2 = ((4 : ℤ) : ℝ)/2
    rw [r62]
    norm_num
  · change f 6 3 = ((6 : ℤ) : ℝ)/2
    rw [r63]
    norm_num
  · change f 6 4 = ((7 : ℤ) : ℝ)/2
    rw [r64]
    norm_num
  · change f 6 5 = ((9 : ℤ) : ℝ)/2
    rw [r65]
    norm_num
  · change f 6 6 = ((10 : ℤ) : ℝ)/2
    rw [r66]
    norm_num

end OrderSeven
