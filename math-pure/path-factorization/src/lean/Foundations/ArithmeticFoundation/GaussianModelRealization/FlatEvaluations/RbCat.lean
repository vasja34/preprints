-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.SelfSumOfIsEmpty
public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.SegmentSubsetConvexHullConvexHull

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M] [Fintype Q]
  [Fintype ι] [Fintype κ]

def rbInProof (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def evalEqZeroRbCat (N' M : Type) [Fintype N'] [Fintype M] (q : Q → EuclideanPlane) (δ : ℝ) : MvPolynomialMatrix (N' × Unit) :=
  (MvPolynomialMatrix.sub_polynomial_matrix_congruence N').mul (elimSegmentSubsetConvexHullConvexHull M q δ)

def ElimConditionRbCat (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlane) (δ : ℝ) (e' : MvPolynomialMatrix B) (e : MvPolynomialMatrix A) : Prop :=
  (push (e'.mul (MvPolynomialMatrix.sub_polynomial_matrix_congruence N)) (rbInProof φ)).ZXCondition (e.mul (evalEqZeroRbCat N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem injective_in_proof_rb_cat {φ : B × N → A × N'} (hφ : Function.Injective φ) : Function.Injective (rbInProof φ) :=
  fun _ _ h => hφ (Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h))

omit [Fintype A] [Fintype B] in
theorem elim_condition_rb_cat {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → EuclideanPlane) {δ : ℝ}
    {e' : MvPolynomialMatrix B} {e : MvPolynomialMatrix A} {ψ' ψ} (heImpl : ImpCongrRightData e' ψ') (he : ImpCongrRightData e ψ)
    (hInrBound : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (hlab : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.finsuppStrictBound ≤ e.finsuppStrictBound + δ) : ElimConditionRbCat φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (evalEqZeroRbCat N' M q δ)).X l := fun β =>
    Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have hRbInProof : ∀ β β', (∀ l, (e.mul (evalEqZeroRbCat N' M q δ)).d l = 0 → χ β l = χ β' l) → β = β' := fun β β' h =>
    hφ (Prod.ext (hInrBound _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine push_zx_condition (injective_in_proof_rb_cat hφ) (heImpl.mul (ImpCongrRightData.sub_polynomial_matrix_congruence N)) χ ?_ (fun β => ?_) (fun α x β h h₀ => ⟨β, ?_⟩)
    ?_ ?_ ?_
  · rintro (l | l | l) x
    exacts [he.wt l x, rfl, rfl]
  · have h₃ : (elimSegmentSubsetConvexHullConvexHull M q δ).T () (fun _ => c β) = 1 := ite_eq_left fun _ _ => rfl
    exact (congrArg₂ (· * ·) (he.one _)
      ((congrArg₂ (· * ·) ((ImpCongrRightData.sub_polynomial_matrix_congruence N').one (φ β).2) h₃).trans (mul_one 1))).trans (mul_one 1)
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.1 h₂
    have h₁ := he.x_identity_polynomial_matrix_congruence h₁
    have h₂ := (ImpCongrRightData.sub_polynomial_matrix_congruence N').x_identity_polynomial_matrix_congruence h₂
    have h₃ : ∀ u v, x (.inr (.inr u)) = x (.inr (.inr v)) := by_contra fun H => h₃ (ite_eq_right H)
    have hα : α.1 = (φ β).1 := hInrBound _ _ fun l hl => (congrFun h₁ l).symm.trans (h₀ (.inl l) hl)
    refine ⟨Prod.ext hα (Prod.ext ((congrFun h₂ ()).symm.trans (h₀ (.inr (.inl ())) rfl)) rfl), funext ?_⟩
    rintro (l | l | l)
    · exact (congrFun h₁ l).trans (by rw [hα])
    · exact h₀ _ rfl
    · exact (h₃ l none).trans (h₀ (.inr (.inr none)) rfl)
  · rintro (l | l)
    · exact (hlab l).imp_right fun h => ⟨.inr (.inr (some _)), h.1.choose_spec⟩
    · exact .inl rfl
  · rintro (l | l) β β' h
    · rcases hlab l with h₀ | ⟨⟨p, hp⟩, h₀⟩
      · rw [hRbInProof β β' fun l' hl' => h l' (hl'.trans h₀.symm)]
      · exact h₀ β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · rw [hRbInProof β β' h]
  · change e'.finsuppStrictBound + 0 ≤ e.finsuppStrictBound + (0 + δ)
    rwa [add_zero, zero_add]

theorem ideal_membership_eq_zero (A : Type) [Fintype A] : (MvPolynomialMatrix.sub_polynomial_matrix_congruence A).idealMembership = 0 := by simp [MvPolynomialMatrix.idealMembership, MvPolynomialMatrix.sub_polynomial_matrix_congruence]

private theorem ideal_membership_le_r {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (δ : ℝ) :
    (evalEqZeroRbCat N' M q δ).idealMembership ≤ R := by
  rw [evalEqZeroRbCat, MvPolynomialMatrix.max_identity_comap_submodule, ideal_membership_eq_zero]
  exact max_le hR (Real.iSup_le (elim_le_r hR hq δ) hR)

theorem adjoin_identity_bound_rb_cat (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlane} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → MvPolynomialMatrix B} {a' : ι → MvPolynomialMatrix B} {b : κ → MvPolynomialMatrix A} {a : ι → MvPolynomialMatrix A} (hb : ∀ k, ElimConditionRbCat φ M q δ (b' k) (b k))
    (ha : ∀ i, ElimConditionRbCat φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).idealMembership ≤ R) (ra' : ∀ i, (a' i).idealMembership ≤ R)
    (normLeC : ∀ k, (b k).idealMembership ≤ R) (aevalMemSubmodule : ∀ i, (a i).idealMembership ≤ R) (m : Matrix κ ι ℚ) :
    (adjoinIdentity 1 b' a' m).ex F 1 ≤ (adjoinIdentity 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) + 2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  have up := (adjoin_identity_matrix F (s := 1) one_pos b' a' m (fun _ : Unit => MvPolynomialMatrix.sub_polynomial_matrix_congruence N) (fun _ : Unit => MvPolynomialMatrix.sub_polynomial_matrix_congruence N) 1
    hR rb' ra' (fun _ => (ideal_membership_eq_zero N).trans_le hR) fun _ => (ideal_membership_eq_zero N).trans_le hR).1
  have down := (adjoin_identity_matrix F (s := 1) one_pos b a m (fun _ : Unit => evalEqZeroRbCat N' M q δ)
    (fun _ : Unit => evalEqZeroRbCat N' M q δ) 1 hR normLeC aevalMemSubmodule (fun _ => ideal_membership_le_r hR hq δ) fun _ => ideal_membership_le_r hR hq δ).2
  have mid := KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_comap_submodule (s := 1) (fun k : κ × Unit => hb k.1) (fun i : ι × Unit => ha i.1)
    (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) one_pos
  have cat : (evalEqZero 1 (evalEqZeroRbCat N' M q δ) (evalEqZeroRbCat N' M q δ)).ex F 1 ≤
      Real.exp ((2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) / 1) := by
    rw [evalEqZeroRbCat, mul_identity_planar_tensor_families, one_identity_comap_submodule F zero_le_one, one_mul]
    exact elim_le_exp F hR hq δ one_pos
  rw [adjoin_identity_identity, one_identity_comap_submodule F zero_le_one, mul_one, adjoin_identity_eq_exp_polynomial_matrix_congruence F (injective_in_proof_rb_cat hφ)] at up
  rw [adjoin_identity_identity] at down
  refine up.trans ((mul_le_mul_of_nonneg_left (mid.trans (down.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cat (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen _ _ _)) (Real.exp_pos _).le))) (Real.exp_pos _).le).trans_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_unique, mul_one, one_mul, div_one, Nat.cast_mul, Real.exp_add]
  ring

def CondSuccCondition (R : ℝ) (e' e : MvPolynomialMatrix A) : Prop := ∃ f, e'.ZXConditionCondition R f ∧ f.LabConvexHullCondition e

theorem CondSuccCondition.up {R : ℝ} {e' e : MvPolynomialMatrix A} (h : CondSuccCondition R e' e) (c : ℝ) : CondSuccCondition R (e'.up c) (e.up c) :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.up c, h₂.up c⟩

theorem CondSuccCondition.mul {R : ℝ} {e' e : MvPolynomialMatrix A} {f' f : MvPolynomialMatrix B} (h : CondSuccCondition R e' e) (h' : CondSuccCondition R f' f) :
    CondSuccCondition R (e'.mul f') (e.mul f) :=
  let ⟨_, h₁, h₂⟩ := h
  let ⟨_, h₁', h₂'⟩ := h'
  ⟨_, h₁.mul h₁', h₂.mul h₂'⟩

def ElimConditionIdealMembership (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlane) (δ R : ℝ) (e' : MvPolynomialMatrix B) (e : MvPolynomialMatrix A) : Prop :=
  ∃ f' f, e'.ZXCondition f' ∧ ElimConditionRbCat φ M q δ f' f ∧ CondSuccCondition R f e ∧ f'.idealMembership ≤ R ∧ f.idealMembership ≤ R

theorem adjoin_identity_le_exp (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlane} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → MvPolynomialMatrix B} {a' : ι → MvPolynomialMatrix B} {b : κ → MvPolynomialMatrix A} {a : ι → MvPolynomialMatrix A} (hb : ∀ k, ElimConditionIdealMembership φ M q δ R (b' k) (b k))
    (ha : ∀ i, ElimConditionIdealMembership φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤ D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (adjoinIdentity 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) * (adjoinIdentity 1 b a m).ex F 1 := by
  choose b₁ b₂ hb₁ hb₂ hMulIdentityRbCat rbChoose rbFlatEvaluations using hb
  choose a₁ a₂ ha₁ ha₂ ha₃ rbRbCat rbRbCatFlatEvaluations using ha
  choose b₃ hMulIdentityRbCat hNormLtOne using hMulIdentityRbCat
  choose a₃ ha₃ hHahnSeriesIdentityRbCat using ha₃
  have h₁ := KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_comap_submodule (s := 1) hb₁ ha₁ m) one_pos
  have h₂ := adjoin_identity_bound_rb_cat F hφ hR hq hb₂ ha₂ rbChoose rbRbCat rbFlatEvaluations rbRbCatFlatEvaluations m
  have h₃ := exp_bound_mv_polynomial_matrix F (s := 1) one_pos hR hMulIdentityRbCat ha₃ m
  have h₄ := exp_identity_mul_le_mul_of_nonneg_left_le F (s := 1) one_pos hNormLtOne hHahnSeriesIdentityRbCat m
  refine h₁.trans (h₂.trans ((mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul_of_nonneg_right h₄
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_))
  rw [mul_assoc, mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen _ _ _)
  have := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ 2 * Real.pi * R)
  linarith

omit [Fintype A] [Fintype B] in
theorem injective_identity_flat_evaluations {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧ ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  choose f hf using fun x => Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin lo).trans_le (h x))
  choose ω hω using fun (β : B × Fin lo) => (hS _ _).1 (mem_coe.1 (hf β.1 ⟨β.2, rfl⟩))
  refine ⟨fun β => (ω β, f β.1 β.2), ?_, hω⟩
  rintro ⟨x, r⟩ ⟨x', r'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : x = x' := (hω (x, r)).symm.trans (by rw [h₁, h₂]; exact hω (x', r'))
  exact Prod.ext rfl ((f x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem injective_identity_rb_cat {m hi : ℕ} (τ : Fin m → A → B) (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧ ∀ β, (φ β).1 = τ β.2 β.1 := by
  have f : ∀ x, S x ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using h x)).some
  have key : ∀ x x' c c', x = x' → f x c = f x' c' → c.1 = c'.1 := by
    rintro x _ c c' rfl H
    rw [(f x).injective H]
  refine ⟨fun β => (τ β.2 β.1, f _ ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_, fun _ => rfl⟩
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : c = c' := key _ _ _ _ h₁ h₂
  exact Prod.ext (hτ c h₁) rfl

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
