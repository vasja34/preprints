module

public import CommonBounds.Block

/-! # Two inputs, even with the same diagonal, may have no least common bound -/

@[expose] public section
noncomputable section
namespace CommonBounds

def blockCeiling (x : ℝ) := max (rampTrackValue (1/4) (1/16) x) (2*x-1)
def singleTurn : Sheet := draw (rampTrackValue (1/4) (1/16))

def Pair (C D F : Sheet) : Prop := F = C ∨ F = D

def narrowBlock := blockCopula (7/32) (9/32)
def largeBlock := blockCopula (1/4) (5/8)

theorem one_turn_diagonal (x : ℝ) (hx : UnitPt x) :
    singleTurn x x = blockCeiling x ∧ transposeSheet singleTurn x x = blockCeiling x := by
  have t := (ramp_track (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (0:ℝ) ≤ 1/16)).diagonal hx
  exact ⟨t,t⟩

theorem one_turn_input : BelowDiag blockCeiling singleTurn :=
  ⟨(ramp_track (by norm_num) (by norm_num)).copula,fun x e => (one_turn_diagonal x e).1.le⟩

theorem one_turn_fill : singleTurn (5/16) (1/4) = 1/4 := by norm_num [singleTurn,draw,rampTrackValue]

theorem broken_not_convex : ¬ Bends 0 1 (fun t => t-blockCeiling t) := by
  intro h
  have c := h (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 ≤ 5/16)
    (by norm_num : (5:ℝ)/16 ≤ 3/8) (by norm_num)
  norm_num [Chord,blockCeiling,rampTrackValue] at c

theorem small_choice : Shaped narrowBlock ∧ Covers (BelowDiag blockCeiling) narrowBlock ∧
    narrowBlock (1/4) (1/4) = 15/64 := by
  refine ⟨block_shaped (by norm_num) (by norm_num) (by norm_num),
    block_covers (by norm_num) (by norm_num) (by norm_num) (by norm_num [blockCeiling,rampTrackValue]),?_⟩
  norm_num [narrowBlock,blockCopula,rowMix,blockStart,blockEnd,portion]

theorem large_choice : Shaped largeBlock ∧ Covers (BelowDiag blockCeiling) largeBlock ∧
    largeBlock (5/16) (5/16) = 25/96 := by
  refine ⟨block_shaped (by norm_num) (by norm_num) (by norm_num),
    block_covers (by norm_num) (by norm_num) (by norm_num) (by norm_num [blockCeiling,rampTrackValue]),?_⟩
  norm_num [largeBlock,blockCopula,rowMix,blockStart,blockEnd,portion]

theorem forced_loss {D : Sheet} (f : Under singleTurn D) (g : Under (transposeSheet singleTurn) D)
    (u : Under D narrowBlock) (v : Under D largeBlock) :
    D (1/4) (1/4)+D (5/16) (5/16) - D (1/4) (5/16) - D (5/16) (1/4) ≤ -(1/192) := by
  have a : UnitPt (1/4) := by constructor <;> norm_num
  have t : UnitPt (5/16) := by constructor <;> norm_num
  have e := g a t
  unfold transposeSheet at e
  linarith only [f t a,e,u a a,v t t,small_choice.2.2,large_choice.2.2,one_turn_fill]

theorem incompatible {D : Sheet} (d : Copula D) (f : Under singleTurn D)
    (g : Under (transposeSheet singleTurn) D) (u : Under D narrowBlock) (v : Under D largeBlock) : False := by
  have a : (0:ℝ) ≤ 1/4 := by norm_num
  have b : (1:ℝ)/4 ≤ 5/16 := by norm_num
  have c : (5:ℝ)/16 ≤ 1 := by norm_num
  have k := d.rect a b c a b c
  unfold Mass at k
  linarith only [k,forced_loss f g u v]

theorem no_least_ceiling : ¬ ∃ D, LeastBound (BelowDiag blockCeiling) D := by
  rintro ⟨D,c,f,u⟩
  exact incompatible c.toCopula (f one_turn_input) (f one_turn_input.flip)
    (u small_choice.1 small_choice.2.1) (u large_choice.1 large_choice.2.1)

theorem no_least_pair : ¬ ∃ D, LeastBound (Pair singleTurn (transposeSheet singleTurn)) D := by
  have h : ∀ ⦃B⦄, Covers (BelowDiag blockCeiling) B → Covers (Pair singleTurn (transposeSheet singleTurn)) B := by
    rintro B g F (rfl|rfl)
    · exact g one_turn_input
    · exact g one_turn_input.flip
  rintro ⟨D,c,f,u⟩
  exact incompatible c.toCopula (f (Or.inl rfl)) (f (Or.inr rfl))
    (u small_choice.1 (h small_choice.2.1)) (u large_choice.1 (h large_choice.2.1))

theorem no_shaped_join : ∃ F G, Shaped F ∧ Shaped G ∧ ¬ ∃ D, LeastBound (Pair F G) D := by
  have a := one_turn_input.1
  have h : ∀ ⦃B⦄, Shaped B → Covers (BelowDiag blockCeiling) B →
      Covers (Pair (alternatingLimit singleTurn) (alternatingLimit (transposeSheet singleTurn))) B := by
    rintro B s f F (rfl|rfl)
    · exact a.hull_under (f one_turn_input) s.bend
    · exact a.flip.hull_under (f one_turn_input.flip) s.bend
  refine ⟨_,_,a.hull_shaped,a.flip.hull_shaped,?_⟩
  rintro ⟨D,c,f,u⟩
  apply incompatible c.toCopula _ _
    (u small_choice.1 (h small_choice.1 small_choice.2.1))
    (u large_choice.1 (h large_choice.1 large_choice.2.1))
  · exact fun _ _ i j => (a.to_hull i j).trans (f (Or.inl rfl) i j)
  exact fun _ _ i j => (a.flip.to_hull i j).trans (f (Or.inr rfl) i j)

end CommonBounds
