module

public import CommonBounds

/-! # Exact checks for the reader's calculations -/

@[expose] public section
noncomputable section
namespace Reading
open CommonBounds

theorem first_two {B : Sheet} (s : Shaped B) (h : 1/16 ≤ B (1/4) (1/16))
    (k : 1/64 ≤ B (1/64) (1/8)) :
    4/256 ≤ B (1/16) (1/16) ∧ 2/256 ≤ B (1/64) (1/16) ∧
    24/(5*256) ≤ B (1/16) (1/16) := by
  have t : UnitPt (1/16) := by constructor <;> norm_num
  have r : UnitPt (1/64) := by constructor <;> norm_num
  have a := s.bend.1 t.1 t.2 le_rfl t.1 (by norm_num : (1:ℝ)/16 ≤ 1/4) (by norm_num)
  have b := s.bend.2 r.1 r.2 le_rfl t.1 (by norm_num : (1:ℝ)/16 ≤ 1/8) (by norm_num)
  have c := s.bend.1 t.1 t.2 r.1 (by norm_num : (1:ℝ)/64 ≤ 1/16)
    (by norm_num : (1:ℝ)/16 ≤ 1/4) (by norm_num)
  unfold Chord at a b c
  simp only [s.zeroLeft t,s.zeroRight r] at a b
  exact ⟨by linarith,by linarith,by linarith⟩

theorem title_value :
    independence (1/16) (1/16) = 1/256 ∧
    (∀ ⦃C⦄, BelowDiag squareCeiling C → C (1/16) (1/16) ≤ 1/256) ∧
    quadraticBound (1/16) (1/16) = 5/256 ∧
    (∀ ⦃D⦄, Separate 0 1 D → Covers (BelowDiag squareCeiling) D → 5/256 ≤ D (1/16) (1/16)) := by
  have t : UnitPt (1/16) := by constructor <;> norm_num
  refine ⟨by norm_num [independence],?_,sixteenth_value,?_⟩
  · exact fun _ c => (c.2 t).trans_eq (by norm_num [squareCeiling])
  exact fun _ h d => sixteenth_value.ge.trans (global_separate.2.2 h d t t)

theorem contact_numbers :
    chainValue (1/4) 1 = 4/256 ∧ chainValue (1/8) 2 = 24/(5*256) ∧
    chainValue (1/8) 2 < quadraticBound (1/16) (1/16) := by
  rw [sixteenth_value]
  norm_num [chainValue,chainSlope,nextSlope]

theorem second_cut :
    independence (1/4) (1/4) = 1/16 ∧
    chainValue (1/2) 1 = 1/8 ∧ chainValue (1/4) 2 = 1/7 ∧
    quadraticBound (1/4) (1/4) = 7/48 := by
  have a := global_at_cut (by norm_num : (0:ℝ) ≤ 1/2) le_rfl
  norm_num at a
  norm_num [independence,chainValue,chainSlope,nextSlope,a]

theorem one_contact_fails :
    independence (1/4) (1/16) = 1/64 ∧ ¬ Covers (BelowDiag squareCeiling) independence := by
  refine ⟨by norm_num [independence],?_⟩
  intro h
  have g := (quad_gate.meets h (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)).2
  rw [quadraticContact,ite_eq_left (by norm_num),show Real.sqrt ((1:ℝ)/16) = 1/4 from
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)] at g
  norm_num [independence] at g

theorem false_rectangle :
    ¬ Copula quadraticTop ∧
    (15:ℝ)/64+25/96-1/4-1/4 = -1/192 := by
  refine ⟨?_,by norm_num⟩
  intro h
  have q := h.rect (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 ≤ 1/2) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 ≤ 1/2) (by norm_num)
  unfold Mass at q
  linarith only [q,bad_square.2.2]

theorem distinct_inputs {C : Sheet} (f : BelowDiag squareCeiling C)
    (g : 1/16 ≤ C (1/4) (1/16)) (h : 1/64 ≤ C (1/64) (1/8)) : False := by
  have a : UnitPt (1/64) := by constructor <;> norm_num
  have b : UnitPt (1/16) := by constructor <;> norm_num
  have c : UnitPt (1/4) := by constructor <;> norm_num
  have w := f.1.rect a.1 (by norm_num : (1:ℝ)/64 ≤ 1/4) c.2 b.1
    (by norm_num : (1:ℝ)/16 ≤ 1/4) c.2
  have m := f.1.mono_y a (by norm_num) (by norm_num : (1:ℝ)/8 ≤ 1/4) c.2
  have u := f.2 b
  have v := f.2 c
  unfold Mass at w
  unfold squareCeiling at u v
  have z := f.1.mono_x a.1 (by norm_num : (1:ℝ)/64 ≤ 1/16) b.2 b
  linarith only [w,u,v,m,h,g,z]

theorem same_five :
    ∃ B, SquareCover B ∧ B (1/16) (1/16) = 5/256 ∧
      3/8 + 1/(96*Real.exp 1) < B (1/2) (1/2) := by
  have i : UnitPt (1/16) := by constructor <;> norm_num
  have j : UnitPt (1/2) := by constructor <;> norm_num
  have z : UnitPt (3/8) := by constructor <;> norm_num
  have w := Pulse.equal_match (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  have d := w.initial i i (by norm_num [Pulse.start,Pulse.equalEnds,Pulse.motion])
  have e := w.departure (x := 3/8) (by norm_num [Pulse.start,Pulse.equalEnds,Pulse.motion]) le_rfl
  refine ⟨_,w.covers,d.trans sixteenth_value,?_⟩
  have p := centre_value.ge.trans (w.covers.above j j)
  exact lt_of_le_of_ne p fun q => e.ne ((centre_characterization w.covers).mp q.symm z z).symm

theorem center_square {B : Sheet} (k : SquareCover B) :
    (∀ ⦃x y⦄, InCore x → InCore y → excess B x y ≤ 4*excess B (1/2) (1/2)) ∧
    (B (1/2) (1/2) = 3/8 + 1/(96*Real.exp 1) ↔ Agrees B quadraticBound) := by
  have m : Inside (1/2) := by constructor <;> norm_num
  refine ⟨?_,centre_characterization k⟩
  have t := k.two_chords m m
  rw [show chordFactor (1/2) = 2 by norm_num [chordFactor],show (2:ℝ)*2=4 by norm_num] at t
  exact t

theorem four_cuts :
    Identifies (7/16) (9/16) ∧ Identifies (3/8) (1/2) ∧
    Identifies (3/8) (3/8) ∧ ¬ Identifies (3/8) (5/8) := by
  refine ⟨CentralTest.identifies ?_,CentralTest.identifies ?_,CentralTest.identifies ?_,?_⟩
  · norm_num [CentralTest, InCore]
  · norm_num [CentralTest, InCore]
  · norm_num [CentralTest, InCore]
  rw [identifies_iff (by constructor <;> norm_num) (by constructor <;> norm_num)]
  norm_num [CentralTest, InCore]

theorem read_back {x : ℝ} (i : UnitPt x) (l : x ≤ 1/16) :
    quadraticBound x (1/16) = x ↔ x ≤ 1/256 := by
  have j : UnitPt (1/16) := by constructor <;> norm_num
  have t : UnitPt (1/2) := by constructor <;> norm_num
  rw [← common_global i j,quadratic_tent.read_left i j l t (by norm_num [quadraticGap]),
    parabolic_quad]
  norm_num [squareCeiling]

theorem nine_to_four {B : Sheet} (c : SquareCover B) :
    2*excess B (7/16) (9/16) ≤ 3*excess B (1/2) (9/16) ∧
    2*excess B (1/2) (9/16) ≤ 3*excess B (1/2) (1/2) := by
  have u : InCore (9/16) := by constructor <;> norm_num
  have v : InCore (1/2) := by constructor <;> norm_num
  have m := c.flip.core_rows u (by norm_num : (3:ℝ)/8 ≤ 7/16)
    (by norm_num : (7:ℝ)/16 ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 5/8) le_rfl
  have n := c.core_rows v le_rfl (by norm_num : (3:ℝ)/8 ≤ 1/2)
    (by norm_num : (1:ℝ)/2 ≤ 9/16) u.2
  unfold Chord at m n
  simp only [excess_flip] at m
  have a : UnitPt (5/8) := by constructor <;> norm_num
  have b : UnitPt (3/8) := by constructor <;> norm_num
  exact ⟨by linarith only [m,c.excess_nonneg a u.unit],
    by linarith only [n,c.excess_nonneg v.unit b]⟩

end Reading

#print axioms Reading.first_two
#print axioms Reading.title_value
#print axioms Reading.contact_numbers
#print axioms Reading.second_cut
#print axioms Reading.one_contact_fails
#print axioms Reading.false_rectangle
#print axioms Reading.distinct_inputs
#print axioms Reading.same_five
#print axioms Reading.center_square
#print axioms Reading.four_cuts
#print axioms Reading.read_back
#print axioms Reading.nine_to_four
