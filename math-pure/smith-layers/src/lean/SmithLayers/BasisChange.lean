module

public import SmithLayers.Copies
public import SmithLayers.OnePosition

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

variable {R : Type} [CommRing R] {A B C E I : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq I]

/-- The projection may keep redundant rows. Taking π = 1 − J L always works. -/
def QuotientRows (J : Matrix E A R) (π : Matrix C E R) : Prop :=
  ∃ (L : Matrix A E R) (U : Matrix E C R), L * J = 1 ∧ π * J = 0 ∧ J * L + U * π = 1

def Retracts (K : Matrix E B R) : Prop := ∃ L : Matrix B E R, L * K = 1

/-- The two systems of rows generate one another after an invertible
change of the unknowns. Include a zero on every unused source coordinate. -/
def Presents (G : Matrix C B R) (q : B → R) : Prop :=
  ∃ (V W : Matrix B B R) (X : Matrix B C R) (Y : Matrix C B R),
    V * W = 1 ∧ W * V = 1 ∧ X * (G * V) = Matrix.diagonal q ∧
    Y * Matrix.diagonal q = G * V

theorem canonical_rows {J : Matrix E A R} {L : Matrix A E R}
    (e : L * J = 1) : QuotientRows J (1 - J * L) := by
  refine ⟨L, 1, e, ?_, ?_⟩
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, e, Matrix.mul_one, sub_self]
  · rw [Matrix.one_mul, add_sub_cancel]

theorem QuotientRows.cast {J : Matrix E A ℤ} {π : Matrix C E ℤ} (s : QuotientRows J π)
    (R : Type) [CommRing R] :
    QuotientRows (intMatrixCast R J) (intMatrixCast R π) := by
  obtain ⟨L,U,a,b,c⟩ := s
  refine ⟨intMatrixCast R L, intMatrixCast R U, ?_, ?_, ?_⟩
  · rw [← cast_product, a, cast_id]
  · rw [← cast_product, b, cast_nil]
  · rw [← cast_product, ← cast_product, ← cast_sum, c, cast_id]

omit [DecidableEq E] [Fintype B] in
theorem Retracts.cast {K : Matrix E B ℤ} (s : Retracts K) (R : Type) [CommRing R] :
    Retracts (intMatrixCast R K) := by
  obtain ⟨L,a⟩ := s
  refine ⟨intMatrixCast R L, ?_⟩
  rw [← cast_product, a, cast_id]

theorem Presents.cast {G : Matrix C B ℤ} {q : B → ℤ} (s : Presents G q)
    (R : Type) [CommRing R] :
    Presents (intMatrixCast R G) (fun b => (q b : R)) := by
  obtain ⟨V,W,X,Y,v,w,a,b⟩ := s
  refine ⟨intMatrixCast R V, intMatrixCast R W, intMatrixCast R X, intMatrixCast R Y,
    ?_, ?_, ?_, ?_⟩
  · rw [← cast_product, v, cast_id]
  · rw [← cast_product, w, cast_id]
  · rw [← cast_product, ← cast_product, a, cast_diag]
  · rw [← cast_diag, ← cast_product, b, cast_product]

theorem Presents.same (q : B → R) : Presents (Matrix.diagonal q) q := by
  exact ⟨1,1,1,1,by simp⟩

variable {M : SubmoduleSystem.{0} R}

theorem pre_diagonal (H : M.Sub I) (q : B → R) :
    (copies B H).comap (amp I (Matrix.diagonal q)) =
      Sub.pi (fun b => H.comap (mulId I (q b))) := by
  apply Sub.ext
  intro x
  rw [Sub.submodule_system_iff_arithmetic_action, copies, Sub.submodule_system_iff,
    Sub.submodule_system_iff]
  apply forall_congr'
  intro b
  rw [col_action, Sub.submodule_system_iff_arithmetic_action, act_scalar_identity]
  simp [Matrix.diagonal_apply]

omit [DecidableEq A] [DecidableEq B] in
theorem rows_weaker (H : M.Sub I) (G : Matrix C B R) (X : Matrix A C R) :
    (copies C H).comap (amp I G) ≤ (copies A H).comap (amp I (X * G)) := by
  rw [amp_mul, ← Sub.comap_eq_v]
  exact Sub.monotone_setoid _ (Sub.comap_submodule_iff.mp (copies_map H X))

omit [DecidableEq A] [DecidableEq B] in
theorem equivalent_rows (H : M.Sub I) {G : Matrix C B R} {D : Matrix A B R}
    {X : Matrix A C R} {Y : Matrix C A R} (a : X * G = D) (b : Y * D = G) :
    (copies C H).comap (amp I G) = (copies A H).comap (amp I D) :=
  le_antisymm (a ▸ rows_weaker H G X) (b ▸ rows_weaker H D Y)

theorem change_tests (L : MeasuredSubmoduleSystem.{0} R) (P Q H : L.Sub I)
    {G : Matrix C B R} {q : B → R} (s : Presents G q) :
    L.rel (copies B Q) ((copies C H).comap (amp I G) ⊓ copies B (P ⊔ H)) =
      ∑ b, toll L P Q H (q b) := by
  obtain ⟨V,W,X,Y,v,w,a,b⟩ := s
  conv_lhs => lhs; rw [← onto_copies Q v]
  rw [image_rel, Sub.comap_submodule_identity_order_on_submodules,
    pre_copies _ w, Sub.comap_eq_v, ← amp_mul, equivalent_rows H a b,
    pre_diagonal, copies, copies, ← Sub.sub_identity_det_eq_from_cols,
    L.rel_identity_measured_systems]
  rfl

end SmithLayers.Measure
