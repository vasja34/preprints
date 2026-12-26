module

public import SmithLayers.Comparison

@[expose] public section

noncomputable section
namespace SmithLayers.Observer
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Measure
open scoped ENNReal

open FiniteMassSubmoduleSystem
variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {I J L : Type}
  [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]
variable {E : Data} (g : Arithmetic E) (f : Strict D E)

omit [DecidableEq I] in
theorem Strict.monotone {S T : D.q.M.Sub I} (e : S ≤ T) : f.app S ≤ f.app T := by
  classical
  have t := f.image (Matrix.fromCols (1 : Matrix I I ℤ) 1) (S.directSum T)
  rw [cast_cols,cast_id,Measure.map_sum,Sub.matrix_eq_s,Sub.matrix_eq_s,sup_eq_right.mpr e,
    f.direct,Measure.map_sum,Sub.matrix_eq_s,Sub.matrix_eq_s] at t
  exact le_sup_left.trans t.ge

omit [DecidableEq I] [DecidableEq J] in
theorem read_mono (t : Matrix J I ℤ) {S T : D.q.M.Sub I} (e : S ≤ T) :
    reading D p t S ≤ reading D p t T := by
  unfold reading dim
  rw [image_rel,image_rel]
  exact rel_left _ ((D.red p).monotone e) _

include h

omit [DecidableEq I] [DecidableEq J] in
theorem sandwich (t : Matrix J I ℤ) {U S T V : D.q.M.Sub I}
    (b : S ≤ V) (c : U ≤ T) (u : U ≤ V) :
    (reading D p t S).toReal - (reading D p t T).toReal ≤ rank V - rank U := by
  have a := (read_mono p t b).trans ((image_bound (D.special p).M
    (intMatrixCast _ t) (D.red p V) (D.red p U)).trans (add_le_add le_rfl (read_mono p t c)))
  have w : reading D p t S + dim D.q.M U ≤ dim D.q.M V + reading D p t T := by
    rw [← reduction_dim h p U,← reduction_dim h p V]
    unfold dim
    rw [(D.special p).M.rel_add bot_le ((D.red p).monotone u), add_right_comm]
    exact add_le_add_left a _
  have z := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨dim_finite _ _,show reading D p t T ≠ ∞ from dim_finite _ _⟩) w
  rw [ENNReal.toReal_add (show reading D p t S ≠ ∞ from dim_finite _ _) (dim_finite _ _),
    ENNReal.toReal_add (dim_finite _ _) (show reading D p t T ≠ ∞ from dim_finite _ _)] at z
  change (reading D p t S).toReal + rank U ≤ rank V + (reading D p t T).toReal at z
  linarith

omit [DecidableEq I] [DecidableEq J] in
theorem lipschitz (t : Matrix J I ℤ) {U S T V : D.q.M.Sub I}
    (b : S ≤ V) (c : U ≤ T) (e : U ≤ S) (d : T ≤ V) :
    |(reading D p t S).toReal - (reading D p t T).toReal| ≤ rank V - rank U := by
  exact abs_sub_le_iff.mpr ⟨sandwich h p t b c (e.trans b),sandwich h p t d e (c.trans d)⟩

include g in
theorem generated_suffice (e : ∀ {A B : Type} [Fintype A] [Fintype B] (t : Matrix B A ℤ)
    (S : D.q.M.Sub A), SubmoduleSystem.GeneratedBy (cutsOf D.q) A S →
    reading D p t S = reading E p t (f.app S)) : f.agrees p := by
  intro A B _ _ t S
  have z : (reading D p t S).toReal = (reading E p t (f.app S)).toReal := by
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε pos
    obtain ⟨V,b,d⟩ := h.density A S (ε/2) (half_pos pos)
    have x := lipschitz h p t (S:=S) (T:=V) le_sup_left inf_le_right inf_le_left le_sup_right
    have y := lipschitz g p t (f.monotone (show S ≤ S ⊔ V from le_sup_left))
      (f.monotone (show S ⊓ V ≤ V from inf_le_right)) (f.monotone inf_le_left)
      (f.monotone le_sup_right)
    have r (W : D.q.M.Sub A) : rank (f.app W) = rank W := congrArg ENNReal.toReal (f.size W)
    rw [r,r, ← e t V b] at y
    rw [abs_le] at x y ⊢
    constructor <;> linarith
  rw [← ENNReal.ofReal_toReal (show reading D p t S ≠ ∞ from dim_finite _ _),
    ← ENNReal.ofReal_toReal (show reading E p t (f.app S) ≠ ∞ from dim_finite _ _),z]

end SmithLayers.Observer
