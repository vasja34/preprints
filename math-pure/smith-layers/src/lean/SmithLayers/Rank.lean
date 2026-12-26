module

public import SmithLayers.Padded

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

variable {B D E F : Type} [Fintype B] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq B] [DecidableEq D] {M : Matrix E B ℤ} {N : Matrix F D ℤ}

theorem Reform.card (a : Reform M N) : Fintype.card B = Fintype.card D := by
  obtain ⟨V,W,_,_,v,w,_,_⟩ := a
  have s := (Matrix.rank_mul_le_left V W).trans V.rank_le_card_width
  have t := (Matrix.rank_mul_le_left W V).trans W.rank_le_card_width
  rw [v,Matrix.rank_one] at s
  rw [w,Matrix.rank_one] at t
  exact le_antisymm s t

theorem Reform.rank_le (a : Reform M N) (K : Type) [Field K] :
    (intMatrixCast K N).rank ≤ (intMatrixCast K M).rank := by
  obtain ⟨V,_,X,_,_,_,x,_⟩ := a
  rw [← x, cast_product, cast_product]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

theorem Reform.rank (a : Reform M N) (K : Type) [Field K] :
    (intMatrixCast K M).rank = (intMatrixCast K N).rank :=
  le_antisymm (a.symm.rank_le K) (a.rank_le K)

theorem field_rank {q : D → ℤ} (a : Reform M (Matrix.diagonal q))
    (K : Type) [Field K] [DecidableEq K] :
    (intMatrixCast K M).rank = (Finset.univ.filter fun i => (q i : K) ≠ 0).card := by
  rw [a.rank, cast_diag, Matrix.rank_diagonal, Fintype.card_subtype]

theorem field_sum {q : D → ℤ} (a : Reform M (Matrix.diagonal q))
    (K : Type) [Field K] [DecidableEq K] :
    (intMatrixCast K M).rank = ∑ i, if (q i : K) = 0 then 0 else 1 := by
  rw [field_rank a, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp

theorem rational_count {q : D → ℤ} (a : Reform M (Matrix.diagonal q)) :
    (intMatrixCast ℚ M).rank = (Finset.univ.filter fun i => q i ≠ 0).card := by
  rw [field_rank a]
  simp

theorem rename_diag (q : D → ℤ) (e : B ≃ D) :
    Reform (Matrix.diagonal q) (Matrix.diagonal (q ∘ e)) := by
  let u := fun (G : Type) (_ : AddCommGroup G) (x : D → G) (b : B) => x (e b)
  have a : Natural u := fun _ _ _ _ _ _ _ => rfl
  apply a.reform (e.symm.arrowCongr (Equiv.refl ℤ)).bijective
  intro G _ x
  rw [diagonal,diagonal]
  simp only [funext_iff,Pi.zero_apply,u,Function.comp_apply]
  exact ⟨fun t b => t (e b), fun t d => by simpa only [e.apply_symm_apply] using t (e.symm d)⟩

theorem Reform.entries {q : D → ℤ} (a : Reform M (Matrix.diagonal q)) :
    ∃ e : B ≃ D, Presents M (q ∘ e) := by
  let e := Fintype.equivOfCardEq a.card
  exact ⟨e,(reform_diag M _).mp (a.trans (rename_diag q e))⟩

omit [DecidableEq B] [DecidableEq D] in
theorem rank_transpose (M : Matrix E B ℤ) (K : Type) [Field K] :
    (intMatrixCast K M.transpose).rank = (intMatrixCast K M).rank :=
  Matrix.rank_transpose (intMatrixCast K M)

end SmithLayers.Integral
