-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.Val

@[expose] public section

namespace IntegralBoundCenCondition
open Finset MulUnusedSectionVarsTheory hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition)
noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

def finrankLeMinpoly {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma card_lt_card_equiv_fin_lt (h : S j) : finrankLeMinpoly S j < #{j | S j} :=
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
lemma i_eq_j (h : S i) (h' : S j) (e : finrankLeMinpoly S i = finrankLeMinpoly S j) : i = j := by
  have k : ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → finrankLeMinpoly S i < finrankLeMinpoly S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
end

end
end IntegralBoundCenCondition
