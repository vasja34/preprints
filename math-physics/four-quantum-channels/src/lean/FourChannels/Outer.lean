module

public import FourChannels.Wide

@[expose] public section
noncomputable section

namespace FourChannels
open Matrix Kind
open scoped ComplexOrder MatrixOrder

variable {D : Type} [Fintype D] [DecidableEq D] {T : Table D}

def Positive (T : Table D) : Prop :=
  ∀ X, X.PosSemidef → (operate T X).PosSemidef

def AtOne (T : Table D) (z : D) : Prop :=
  (operate T (Matrix.single z z 1)).IsHermitian

omit [DecidableEq D] in
theorem CP.to_positive (h : CP T) : Positive T := by
  intro X hx
  have v := h Unit _ (hx.submatrix (Prod.snd : Unit × D → D))
  exact v.submatrix (fun a => ((),a))

theorem Positive.at_one (h : Positive T) (z : D) : AtOne T z := by
  apply (h _ _).isHermitian
  let u : D → ℂ := fun a => if a = z then 1 else 0
  have e : Matrix.single z z 1 = vecMulVec u (star u) := by
    ext a b : 1
    simp [u,Matrix.single_apply,vecMulVec_apply,ite_and]
    split_ifs <;> grind
  rw [e]
  exact posSemidef_vecMulVec_self_star u

theorem wings_action (X : Mat D) (a b : D) :
    operate (copyRow D) X a b = X a a ∧ operate (copyCol D) X a b = X b b := by
  simp [operate_entry,copyRow,copyCol,ite_and]

theorem wings_tp : TP (copyRow D) ∧ TP (copyCol D) := by
  constructor <;> intro i j <;> simp [copyRow,copyCol,ite_and]

omit [Fintype D] in
theorem wings_universal : Universal (copyRow D) ∧ Universal (copyCol D) := by
  have e (k : ℕ) : power (copyRow D) k = copyRow (Word D k) ∧
      power (copyCol D) k = copyCol (Word D k) := by
    constructor <;> funext x <;> simp only [power,Quad.map,copyRow,copyCol] <;>
      erw [product_indicator] <;> simp [forall_and,funext_iff]
  constructor
  · intro k _ p x
    rw [(e k).1]
    simp [copyRow,Quad.map]
  · intro k _ p x
    rw [(e k).2]
    simp [copyCol,Quad.map]

theorem wings_forbidden {z w : D} (hn : z ≠ w) :
    ¬ AtOne (copyRow D) z ∧ ¬ AtOne (copyCol D) z ∧ copyRow D ≠ copyCol D := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have v := Matrix.IsHermitian.apply h z w
    simp [operate_unit,copyRow,Ne.symm hn] at v
  · have v := Matrix.IsHermitian.apply h z w
    simp [operate_unit,copyCol,Ne.symm hn] at v
  · have v := congrFun h (leftWing z w)
    simp [leftWing,copyRow,copyCol,Ne.symm hn] at v

def Five (T : Table D) : Prop := Listed T ∨ T = transposeTable D

def Seven (T : Table D) : Prop := Five T ∨ T = copyRow D ∨ T = copyCol D

theorem Flat.options {z w : D} (h : Flat T z) (ht : TP T) (hn : z ≠ w) :
    Seven T ∨ (T = parityTable D ∧ ¬ NoFour T) := by
  by_cases hu : active T (.diag z w)
  · rcases h.wide ht hn hu with rfl|rfl|e
    · exact .inl (.inl (.inl ⟨mixed,rfl⟩))
    · exact .inl (.inl (.inl ⟨uniform,rfl⟩))
    exact .inr e
  left
  rcases h.thin ht hn hu with e|e|e|e|e
  · exact .inl (.inl ⟨dephase,e⟩)
  · exact .inl (.inl ⟨identity,e⟩)
  · exact .inl (.inr e)
  · exact .inr (.inl e)
  · exact .inr (.inr e)

variable [Nontrivial D]

theorem Five.positive (h : Five T) : Positive T := by
  rcases h with ⟨e,rfl⟩|rfl
  · exact ((cp_iff_choi _).mpr (standard_positive e)).to_positive
  exact positivity_boundary.1

theorem Seven.passes (h : Seven T) : TP T ∧ Universal T := by
  rcases h with (⟨e,rfl⟩|rfl)|rfl|rfl
  · exact ⟨(standard_channel e).trace,Listed.universal ⟨e,rfl⟩⟩
  · exact ⟨positivity_boundary.2.1,transpose_universal⟩
  · exact ⟨wings_tp.1,wings_universal.1⟩
  · exact ⟨wings_tp.2,wings_universal.2⟩

omit [Nontrivial D] in
theorem Seven.five {z w : D} (hn : z ≠ w) (h : Seven T) (ha : AtOne T z) : Five T := by
  rcases h with e|rfl|rfl
  · exact e
  · exact (wings_forbidden hn).1 ha |>.elim
  · exact (wings_forbidden hn).2.1 ha |>.elim

end FourChannels
