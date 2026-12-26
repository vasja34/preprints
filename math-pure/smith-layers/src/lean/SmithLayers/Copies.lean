module

public import SmithLayers.Law

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

/-! External coordinates. The internal index comes first in the product. -/

variable {R : Type} [CommRing R] {A B C I : Type}
  {M : SubmoduleSystem.{0} R}

def amp (I : Type) [DecidableEq I] (G : Matrix C B R) : Matrix (I × C) (I × B) R :=
  Matrix.kronecker (1 : Matrix I I R) G

theorem cast_amp [DecidableEq I] (R : Type) [CommRing R] (G : Matrix C B ℤ) :
    intMatrixCast R (amp I G) = amp I (intMatrixCast R G) := by
  ext ⟨i,c⟩ ⟨j,b⟩
  by_cases e : i = j <;> simp [intMatrixCast, amp, Matrix.kronecker, e]

theorem amp_one [DecidableEq I] [DecidableEq B] :
    amp I (1 : Matrix B B R) = 1 := Matrix.one_kronecker_one

theorem amp_mul [DecidableEq I] [Fintype I] [Fintype B]
    (G : Matrix C B R) (J : Matrix B A R) :
    amp I (G * J) = amp I G * amp I J := by
  simpa only [Matrix.one_mul, amp, Matrix.kronecker] using
    Matrix.mul_kronecker_mul (1 : Matrix I I R) 1 G J

theorem amp_add [DecidableEq I] (G J : Matrix C B R) :
    amp I (G + J) = amp I G + amp I J := by
  ext
  simp [amp, Matrix.kronecker, mul_add]

theorem amp_zero [DecidableEq I] : amp I (0 : Matrix C B R) = 0 := by
  ext
  simp [amp, Matrix.kronecker]

theorem cast_product (R : Type) [CommRing R] [Fintype B] (G : Matrix C B ℤ) (J : Matrix B A ℤ) :
    intMatrixCast R (G * J) = intMatrixCast R G * intMatrixCast R J :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem cast_sum (R : Type) [CommRing R] (G J : Matrix C B ℤ) :
    intMatrixCast R (G + J) = intMatrixCast R G + intMatrixCast R J := by
  ext
  simp [intMatrixCast]

theorem cast_id (R : Type) [CommRing R] [DecidableEq B] :
    intMatrixCast R (1 : Matrix B B ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem cast_nil (R : Type) [CommRing R] : intMatrixCast R (0 : Matrix C B ℤ) = 0 := by
  ext
  simp [intMatrixCast]

theorem cast_diag (R : Type) [CommRing R] [DecidableEq B] (q : B → ℤ) :
    intMatrixCast R (Matrix.diagonal q) = Matrix.diagonal (fun b => (q b : R)) := by
  ext i j
  by_cases e : i = j <;> simp [intMatrixCast, e]

theorem cast_self (G : Matrix C B ℤ) : intMatrixCast ℤ G = G := by
  ext
  simp [intMatrixCast]

theorem cast_cols (R : Type) [CommRing R] (J : Matrix C A ℤ) (K : Matrix C B ℤ) :
    intMatrixCast R (Matrix.fromCols J K) =
      Matrix.fromCols (intMatrixCast R J) (intMatrixCast R K) := by
  ext i j
  cases j <;> rfl

variable [Fintype I] [Fintype A] [Fintype B] [Fintype C]

def copies (B : Type) [Fintype B] (S : M.Sub I) : M.Sub (I × B) :=
  Sub.pi fun _ : B => S

theorem copies_sup (S H : M.Sub I) :
    copies B (S ⊔ H) = copies B S ⊔ copies B H :=
  Sub.sub_identity_order_on_submodules _ _

theorem copies_inf (S H : M.Sub I) :
    copies B (S ⊓ H) = copies B S ⊓ copies B H :=
  Sub.sub_identity_det_eq_from_cols _ _

theorem copies_bot :
    copies B (⊥ : M.Sub I) = ⊥ := Sub.sub_eq_bot_order_on_submodules

theorem copies_top :
    copies B (⊤ : M.Sub I) = ⊤ := Sub.sub_eq_top_image

theorem copies_rel (L : MeasuredSubmoduleSystem.{0} R) (S H : L.Sub I) :
    L.rel (copies B S) (copies B H) = Fintype.card B * L.rel S H := by
  rw [copies, copies, L.rel_identity_measured_systems]
  simp [nsmul_eq_mul]

theorem copies_dim {K : Type} [Field K] (L : FiniteMassSubmoduleSystem.{0} K) (S : L.Sub I) :
    dim L (copies B S) = Fintype.card B * dim L S := by
  rw [dim, ← copies_bot, copies_rel]
  rfl

omit [Fintype C] in
theorem col_action [DecidableEq I] {W : Type} [AddCommGroup W] [Module R W]
    (G : Matrix C B R) (x : I × B → W) (c : C) :
    (fun i => arithmeticAction W (amp I G) x (i,c)) =
    ∑ b, G c b • (fun i => x (i,b)) := by
  funext i
  simp [arithmetic_action_eq_sum, amp, Matrix.kronecker, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, Finset.sum_apply]

theorem copies_map [DecidableEq I] (S : M.Sub I) (G : Matrix C B R) :
    (copies B S).map (amp I G) ≤ copies C S := by
  rintro _ ⟨x,hx,rfl⟩
  apply Sub.submodule_system_iff.mpr
  intro c
  rw [col_action]
  exact S.1.sum_mem fun b _ => S.1.smul_mem _ (Sub.submodule_system_iff.mp hx b)

theorem pre_copies [DecidableEq I] [DecidableEq B] (S : M.Sub I)
    {K : Matrix C B R} {L : Matrix B C R} (lk : L * K = 1) :
    (copies C S).comap (amp I K) = copies B S := by
  refine le_antisymm ?_ (Sub.comap_submodule_iff.mp (copies_map S K))
  have a := Sub.monotone_setoid (amp I K) (Sub.comap_submodule_iff.mp (copies_map S L))
  rwa [Sub.comap_eq_v, ← amp_mul, lk, amp_one, Sub.comap_one] at a

theorem onto_copies [DecidableEq I] [DecidableEq C] (S : M.Sub I)
    {K : Matrix C B R} {L : Matrix B C R} (kl : K * L = 1) :
    (copies B S).map (amp I K) = copies C S := by
  refine le_antisymm (copies_map S K) ?_
  have a := Sub.mono_identity (amp I K) (copies_map S L)
  rwa [Sub.h_identity, ← amp_mul, kl, amp_one, Sub.matrix_eq_s] at a

end SmithLayers.Measure
