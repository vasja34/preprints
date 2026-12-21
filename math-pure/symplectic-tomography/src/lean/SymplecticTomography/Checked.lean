import SymplecticTomography.Rounding

/-! An accepted certificate is about a concrete list of energy questions.
It also transfers to the corresponding positive cuts, with no claim that
the energy error bound holds in the raw rank units. -/
noncomputable section
open Matrix
namespace SymplecticTomography.Certificate.IntegerTest

def certified (g n : ℕ) (L : List (List ℤ)) (raw unit : ℝ) :=
  let xs := List.ofFn (grid g n L)
  xs.length = budget (Fin g) + 1 ∧
  Fixed integerEnergy id (model (Fin g)) xs ∧
  Fixed singleRank id (model (Fin g)) xs ∧
  (∀ i, normSq (unitDirections (design g n L) i) = 1) ∧
  stable (design g n L) raw ∧ stable (unitDirections (design g n L)) unit ∧
  L.length = n ∧ ∀ row ∈ L, row.length = 2*g

theorem sound {g n d : ℕ} (D : Data g n d) (h : check D = true) :
    certified g n D.labels (cap D.raw) (cap D.unit) := by
  let v := grid g n D.labels
  let V := design g n D.labels
  let T : Table d n := table D.negative
  let P : Table n n := table D.numerator
  let f := D.denominator
  let H := (f : ℝ)⁻¹ • liftZ P
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h,shapeL⟩,_⟩,_⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd,hn⟩,hf⟩,hp⟩,ht⟩,hs⟩,hi⟩,hr⟩,hu⟩ := h
  have hw : witness V (liftZ T) := witness_sound hd ht
  have hin : M V * H = 1 := inverse_sound hf hi
  have hpos : 0 < (f : ℝ) := Int.cast_pos.mpr hf
  have he : liftZ P = (f : ℝ) • H := (smul_inv_smul₀ hpos.ne' (liftZ P)).symm
  have hsym : Hᵀ = H := by
    have h₁ : P = Pᵀ := same_iff.mp hs
    unfold H
    rw [transpose_smul,show (liftZ P)ᵀ = liftZ P from congrArg liftZ h₁.symm]
  have hwpos (i) : 0 < liftRow (weight v) i := by
    exact Int.cast_pos.mpr (of_decide_eq_true (all_iff.mp hp i))
  have hid : Fixed integerEnergy id (model (Fin g)) (List.ofFn v) := by
    intro G hg Y hy h
    apply separates hw hg hy
    exact funext fun i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  refine ⟨by rw [List.length_ofFn,hn,hd,budget,Fintype.card_fin], hid, ?_, ?_,
    stability hw hin hsym (raw_sound hf he hr),
    stability (unit_witness (w_eq v) hwpos hw) (unit_inverse (w_eq v) hwpos hin)
      (weighted_symm _ hsym) (unit_sound hf he hwpos hu), by simpa [shape] using shapeL⟩
  · intro G hg Y hy h
    exact hid _ hg _ hy fun q hq => (tail_inj (pair_nonneg hg.1 _) (pair_nonneg hy.1 _)).mp (h q hq)
  · intro i
    exact norm_units V i ((hwpos i).trans_eq (w_eq v i))

end SymplecticTomography.Certificate.IntegerTest
