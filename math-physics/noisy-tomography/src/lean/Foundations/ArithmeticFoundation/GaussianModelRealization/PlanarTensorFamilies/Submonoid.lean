-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ExpMulReflTransGen

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

open Classical in
def aevalIdentitySubmonoid (p : Prop) : ℚ := if p then 1 else 0

theorem aeval_identity_eq_one {p : Prop} (h : p) : aevalIdentitySubmonoid p = 1 := ite_eq_left h
theorem aeval_identity_eq_zero_submonoid {p : Prop} (h : ¬p) : aevalIdentitySubmonoid p = 0 := ite_eq_right h
theorem aeval_identity_iff_p {p : Prop} : aevalIdentitySubmonoid p ≠ 0 ↔ p := by simp [aevalIdentitySubmonoid]
theorem aeval_identity_identity_trans {p : Prop} {_ : Decidable p} (c : ℚ) : (if p then c else 0) = aevalIdentitySubmonoid p * c := by
  by_cases h : p <;> simp [aevalIdentitySubmonoid, h]
theorem aeval_identity_identity_planar_tensor_families (p q : Prop) : aevalIdentitySubmonoid (p ∧ q) = aevalIdentitySubmonoid p * aevalIdentitySubmonoid q := by
  by_cases h : p <;> by_cases h' : q <;> simp [aevalIdentitySubmonoid, h, h']
theorem aeval_identity_identity_submonoid {J : Type} [Fintype J] (p : J → Prop) : aevalIdentitySubmonoid (∀ j, p j) = ∏ j, aevalIdentitySubmonoid (p j) := by
  classical
  simp only [aevalIdentitySubmonoid, Fintype.prod_boole]
  congr
theorem aeval_identity_identity_symm {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, aevalIdentitySubmonoid (j = a) * f j = f a := by
  classical
  simp [aevalIdentitySubmonoid]
theorem aeval_identity_identity_congr_arg {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, aevalIdentitySubmonoid (a = j) * f j = f a := by
  classical
  simp [aevalIdentitySubmonoid]

section kernels
variable {V V' W W' C : Type} {X : V → Type} {X' : V' → Type} {Y : W → Type} {Y' : W' → Type}
  {y : V → EuclideanPlane} {y' : V' → EuclideanPlane}

def ProdCoeSortCondition (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) (z : EuclideanPlane) (K : (∀ v, X v) → (∀ v, X' v) → C) : Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) → K x₁ x₁' = K x₂ x₂'

def submonoidPlanarTensorFamilies (X : V → Type) (X' : V' → Type) (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, ProdCoeSortCondition y y' z K}

theorem ProdCoeSortCondition.z_mod_iff {z : EuclideanPlane} {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : ProdCoeSortCondition y y' z K) : K ∈ submonoidPlanarTensorFamilies X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩

theorem mul_mem_submonoid {K K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidPlanarTensorFamilies X X' y y') (h' : K' ∈ submonoidPlanarTensorFamilies X X' y y') :
    (fun x x' => K x x' * K' x x') ∈ submonoidPlanarTensorFamilies X X' y y' := mul_mem h h'

theorem prod_mem_submonoid {J : Type} (s : Finset J) {K : J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h : ∀ j ∈ s, K j ∈ submonoidPlanarTensorFamilies X X' y y') : (fun x x' => ∏ j ∈ s, K j x x') ∈ submonoidPlanarTensorFamilies X X' y y' := by
  have e : (fun x x' => ∏ j ∈ s, K j x x') = ∏ j ∈ s, K j := by
    funext x x'
    simp only [Finset.prod_apply]
  exact e ▸ prod_mem h

theorem submonoid_membership (c : ℚ) : (fun _ _ => c) ∈ submonoidPlanarTensorFamilies X X' y y' :=
  ProdCoeSortCondition.z_mod_iff (z := 0) fun _ _ _ _ _ _ => rfl

theorem aeval_identity_mem_submonoid {J : Type} [Finite J] (z : J → EuclideanPlane) (R : J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h : ∀ j, ProdCoeSortCondition y y' (z j) (R j)) {P : (∀ v, X v) → (∀ v, X' v) → Prop}
    (hP : ∀ x x', P x x' ↔ ∀ j, R j x x') : (fun x x' => aevalIdentitySubmonoid (P x x')) ∈ submonoidPlanarTensorFamilies X X' y y' := by
  have := Fintype.ofFinite J
  simp only [hP, aeval_identity_identity_submonoid]
  exact prod_mem_submonoid _ fun j _ => ProdCoeSortCondition.z_mod_iff (z := z j) fun _ _ _ _ h₁ h₂ => by simp only [h j _ _ _ _ h₁ h₂]

theorem submonoid_membership_submonoid {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidPlanarTensorFamilies X X' y y') {w : W → EuclideanPlane} {w' : W' → EuclideanPlane}
    (σ : EuclideanPlane → EuclideanPlane) (φ : (∀ v, Y v) → ∀ v, X v) (φ' : (∀ v, Y' v) → ∀ v, X' v)
    (hφ : ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ' : ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' => K (φ x) (φ' x')) ∈ submonoidPlanarTensorFamilies Y Y' w w' := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact ProdCoeSortCondition.z_mod_iff (z := σ z) fun _ _ _ _ h₁ h₂ =>
      hz _ _ _ _ (fun v hvImpl => hφ v _ _ (hvImpl ▸ h₁)) fun v hvImpl => hφ' v _ _ (hvImpl ▸ h₂)
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact mul_mem_submonoid h h'

theorem submonoid_membership_planar_tensor_families {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidPlanarTensorFamilies X X' y y') :
    (fun x' x => K x x') ∈ submonoidPlanarTensorFamilies X' X y' y := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact ProdCoeSortCondition.z_mod_iff (z := z) fun _ _ _ _ h₁ h₂ => hz _ _ _ _ h₂ h₁
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact mul_mem_submonoid h h'

theorem prod_identity_submonoid {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ submonoidPlanarTensorFamilies X X' y y') (Z : Finset EuclideanPlane) {z₀ : EuclideanPlane}
    (h₀ : z₀ ∈ Z) (hy : ∀ v, y v ∈ Z) (hy' : ∀ v, y' v ∈ Z) :
    ∃ A : EuclideanPlane → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, ProdCoeSortCondition y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  have single : ∀ K : (∀ v, X v) → (∀ v, X' v) → ℚ, ∀ z ∈ Z, ProdCoeSortCondition y y' z K →
      ∃ A : EuclideanPlane → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, ProdCoeSortCondition y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
    refine fun K z hz hK => ⟨fun z' x x' => if z' = z then K x x' else 1, fun z' _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · beta_reduce
      split_ifs with e
      · exact hK _ _ _ _ (e ▸ h₁) (e ▸ h₂)
      · rfl
    · rw [prod_ite_eq', ite_eq_left hz]
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    by_cases hZImpl : z ∈ Z
    · exact single K z hZImpl hz
    · exact single K z₀ h₀ fun _ _ _ _ _ _ =>
        hz _ _ _ _ (fun v hvImpl => absurd (hvImpl ▸ hy v) hZImpl) fun v hvImpl => absurd (hvImpl ▸ hy' v) hZImpl
  | one => exact ⟨1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  | mul K K' _ _ h h' =>
    obtain ⟨A, hA, e⟩ := h
    obtain ⟨A', hA', e'⟩ := h'
    refine ⟨A * A', fun z _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · simp only [Pi.mul_apply, hA z _ _ _ _ h₁ h₂, hA' z _ _ _ _ h₁ h₂]
    · simp only [Pi.mul_apply, e, e', prod_mul_distrib]

theorem submonoid_iff_prod [Fintype V] [Fintype V'] {K : (∀ v, X v) → (∀ v, X' v) → ℚ} :
    K ∈ submonoidPlanarTensorFamilies X X' y y' ↔ ∃ S : ZModPlaceHpRecData ℚ X X' y y', ∀ x x', K x x' = ∏ z, S.A z x x' := by
  classical
  constructor
  · intro h
    obtain ⟨A, hA, e⟩ := prod_identity_submonoid h (insert 0 (univ.image y ∪ univ.image y')) (mem_insert_self _ _)
      (fun v => by simp) fun v => by simp
    refine ⟨{ Z := (insert 0 (univ.image y ∪ univ.image y') : Finset EuclideanPlane), place := Subtype.val
              p := fun v => ⟨y v, by simp⟩, p' := fun v => ⟨y' v, by simp⟩, hp := fun _ => rfl, hp' := fun _ => rfl
              A := fun z => A z
              loc := fun z _ _ _ _ h₁ h₂ => hA z _ _ _ _ (fun v hvImpl => h₁ v (Subtype.ext hvImpl))
                fun v hvImpl => h₂ v (Subtype.ext hvImpl) }, fun x x' => ?_⟩
    exact (e x x').trans (prod_coe_sort _ fun z => A z x x').symm
  · rintro ⟨S, hS⟩
    rw [show K = fun x x' => ∏ z, S.A z x x' from funext₂ hS]
    exact prod_mem_submonoid _ fun z _ => ProdCoeSortCondition.z_mod_iff (z := S.place z) fun _ _ _ _ h₁ h₂ =>
      S.loc z _ _ _ _ (fun v hvImpl => h₁ v (hvImpl ▸ S.hp v)) fun v hvImpl => h₂ v (hvImpl ▸ S.hp' v)

theorem iff_submonoid_submonoid [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A : Type} (T : A → (∀ v, X v) → ℚ)
    (T' : A → (∀ v, X' v) → ℚ) (P : (∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S : ZModPlaceHpRecData ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x') * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ submonoidPlanarTensorFamilies X X' y y', (∀ ω x, T ω x = ∑ x', K x x' * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨_, submonoid_iff_prod.2 ⟨S, fun _ _ => rfl⟩, hT, fun ω x x' h h' =>
      hw ω x x' h fun z => prod_ne_zero_iff.1 h' z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    obtain ⟨S, hS⟩ := submonoid_iff_prod.1 hK
    exact ⟨S, fun ω x => by simp only [← hS, hT], fun ω x x' h h' =>
      hw ω x x' h (hS x x' ▸ prod_ne_zero_iff.2 fun z _ => h' z)⟩

end kernels

theorem KroneckerMapTraceEnd.iff_submonoid {a b : KroneckerMapTraceEnd} {K : (∀ v, a.X v) → (∀ v, b.X v) → ℚ} (hK : K ∈ submonoidPlanarTensorFamilies a.X b.X a.y b.y)
    (hT : ∀ x, a.T x = ∑ x', K x x' * b.T x') (hw : ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.supportLeUniv x ≤ b.supportLeUniv x') :
    a.MatrixTranslateIsSymmPhaseCases b := by
  obtain ⟨S, h, h'⟩ := (iff_submonoid_submonoid (fun _ : Unit => a.T) (fun _ => b.T) fun x x' => a.supportLeUniv x ≤ b.supportLeUniv x').2
    ⟨K, hK, fun _ => hT, fun _ => hw⟩
  exact ⟨S, h (), h' ()⟩

theorem KroneckerMapTraceEnd.ZXCondition.lam_ne_zero {a b : KroneckerMapTraceEnd} (h : a.ZXCondition b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨S, hT, -⟩ := hs
    exact fun hc => ih (funext fun x => by simp [hT, hc])

theorem KroneckerMapTraceEnd.not_not_ite_true_eq (F : Flat) (G : ℝ) {a b : KroneckerMapTraceEnd} (h : a.ZXCondition b) (h' : b.ZXCondition a) : a.ex F G = b.ex F G := by
  by_cases h0 : a.T = 0
  · have hb : b.T = 0 := not_not.1 fun hb => h'.lam_ne_zero hb h0
    simp only [KroneckerMapTraceEnd.ex, h0, hb, ite_true]
  · have hb := h.lam_ne_zero h0
    simp only [KroneckerMapTraceEnd.ex, h0, hb, ite_false, le_antisymm (h.z_mod_bound F h0) (h'.z_mod_bound F hb)]

theorem relation_gt_submonoid {P : Type} [Finite P] {α : P → Type 1} {r : ∀ p, α p → α p → Prop} (hr : ∀ p a, r p a a)
    {a b : ∀ p, α p} (h : ∀ p, Relation.ReflTransGen (r p) (a p) (b p)) :
    Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H : ∀ s : Finset P, Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a
      (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | insert p s hp ih =>
    refine ih.trans ?_
    have e : s.piecewise b a = Function.update (s.piecewise b a) p (a p) := by
      rw [← piecewise_eq_of_notMem s b a hp, Function.update_eq_self]
    rw [piecewise_insert, e, Function.update_idem]
    refine (h p).lift (Function.update (s.piecewise b a) p) fun c c' hc q => ?_
    by_cases hq : q = p
    · subst hq
      simpa using hc
    · simpa [Function.update_of_ne hq] using hr q _

end ArithmeticProofFramework.FlatRealization
