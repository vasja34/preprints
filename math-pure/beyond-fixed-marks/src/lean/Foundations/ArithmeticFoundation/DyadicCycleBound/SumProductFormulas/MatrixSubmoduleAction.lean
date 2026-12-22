-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.ArithmeticAction
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.Isomorphic

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)

set_option maxRecDepth 8000
noncomputable section

variable {l a cardFactorial : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankConditionVal k ↪ Fin (a + 1)) (cd : 𝓜.intermediateFieldFinInf → Fin cardFactorial → F)
variable {X Λ C T matrixSubmoduleCenterInvariant : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype matrixSubmoduleCenterInvariant] {J M : ℕ} (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame)

abbrev MatrixSubmoduleArithmeticAction (matrixSubmoduleCenterInvariant : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := matrixSubmoduleCenterInvariant × Fin (2 ^ (M - j))
def ArithmeticActionMatrixSubmodule (v : X) : Bool → C ⊕ Λ → Prop := ArithmeticActionImpl (st v) (op v)
def equivFinMatrixSubmodule (j : matrixSubmoduleCenterInvariant) (p : LstCardFactorialArgsOps J M) : Option X := equivFinIsomorphic γ (ArithmeticActionMatrixSubmodule st op) (MatrixSubmoduleArithmeticAction matrixSubmoduleCenterInvariant J M) ⟨p.1, j, p.2⟩
def bindCanonicalHeights (j : matrixSubmoduleCenterInvariant) (s : LstCardFactorial J M) : Option T :=
  (equivFinMatrixSubmodule γ st op j s.1).bind fun v => (canonicalHeightsPowerEstimates (ArithmeticActionMatrixSubmodule st op v true) s.2).bind (integrableOnGtNorm (st v))
def elimCanonicalHeights (cl : Option Λ ↪ (Fin J → F)) (j : matrixSubmoduleCenterInvariant) (y : Lst J M γ cardFactorial l (a + 1)) : F :=
  (equivFinMatrixSubmodule γ st op j y.1).elim 0 fun v => (canonicalHeightsPowerEstimates (ArithmeticActionMatrixSubmodule st op v y.2.1) y.2.2.1).elim 0 (cardFactorialOption e cd (st v) (op v) cl) y.2.2.2
def MatrixSubmoduleConditionMatrixSubmoduleAction (matrixSubmoduleCenterInvariant : Type) [Fintype matrixSubmoduleCenterInvariant] (J M : ℕ) : Prop := ∀ v, ∃! p : matrixSubmoduleCenterInvariant × LstCardFactorialArgsOps J M, equivFinMatrixSubmodule γ st op p.1 p.2 = some v

variable {γ st op}

lemma card_identity_matrix_submodule_action (h : J ≤ M) (j : Fin (J + 1)) : card (MatrixSubmoduleArithmeticAction matrixSubmoduleCenterInvariant J M j) * 2 ^ j.1 = card matrixSubmoduleCenterInvariant * 2 ^ M := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

lemma matrix_submodule_matrix_submodule_action (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + dist_bound_power_estimates (ArithmeticActionMatrixSubmodule st op v true)) + dist_bound_power_estimates (ArithmeticActionMatrixSubmodule st op v false)) ≤ card matrixSubmoduleCenterInvariant * (2 ^ M * γ)) :
    MatrixSubmoduleConditionMatrixSubmoduleAction γ st op matrixSubmoduleCenterInvariant J M := fun v => by
  obtain ⟨⟨c, j, p⟩, hp, hu⟩ := equiv_fin_identity_isomorphic (Pl := MatrixSubmoduleArithmeticAction matrixSubmoduleCenterInvariant J M) hγ h1
    (fun j => by rwa [← mul_assoc, card_identity_matrix_submodule_action hM, mul_assoc]) v
  exact ⟨(j, ⟨c, p⟩), hp, fun ⟨j', c', p'⟩ h => by cases hu ⟨c', j', p'⟩ h; rfl⟩

lemma dist_bound_le_cond_matrix_submodule_action {j : matrixSubmoduleCenterInvariant} {p : LstCardFactorialArgsOps J M} {v : X} (h : equivFinMatrixSubmodule γ st op j p = some v) (b : Bool) :
    dist_bound_power_estimates (ArithmeticActionMatrixSubmodule st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ := dist_bound_le_cond h b

lemma canonical_heights_iff_matrix_submodule_action {j : matrixSubmoduleCenterInvariant} {s : LstCardFactorial J M} {t : T} : bindCanonicalHeights γ st op j s = some t ↔ ∃ v i, equivFinMatrixSubmodule γ st op j s.1 = some v ∧
    canonicalHeightsPowerEstimates (ArithmeticActionMatrixSubmodule st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [bindCanonicalHeights, Option.bind_eq_some_iff, integrableOnGtNorm, Option.join_eq_some_iff]

lemma s_identity_matrix_submodule_action (h : MatrixSubmoduleConditionMatrixSubmoduleAction γ st op matrixSubmoduleCenterInvariant J M) {s s' : matrixSubmoduleCenterInvariant × LstCardFactorial J M} {v : X} {i : C ⊕ Λ}
    (c : equivFinMatrixSubmodule γ st op s.1 s.2.1 = some v) (d : canonicalHeightsPowerEstimates (ArithmeticActionMatrixSubmodule st op v true) s.2.2 = some i)
    (c' : equivFinMatrixSubmodule γ st op s'.1 s'.2.1 = some v) (d' : canonicalHeightsPowerEstimates (ArithmeticActionMatrixSubmodule st op v true) s'.2.2 = some i) : s = s' := by
  obtain ⟨j, p, s⟩ := s
  obtain ⟨j', p', s'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  rw [show s = s' from Fin.ext (i_identity d d')]

lemma matrix_submodule_iff_matrix_submodule_action (h : MatrixSubmoduleConditionMatrixSubmoduleAction γ st op matrixSubmoduleCenterInvariant J M) (t : T) :
    (∃ (j : matrixSubmoduleCenterInvariant) (s : LstCardFactorial J M), bindCanonicalHeights γ st op j s = some t) ↔ ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨j, s, h⟩ => let ⟨v, i, h⟩ := canonical_heights_iff_matrix_submodule_action.1 h; ⟨v, i, h.2.2⟩, fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨s, hs⟩ := (canonical_heights_iff_isomorphic (dist_bound_le_cond_matrix_submodule_action hp true) (.inr i)).1 (by simp [ArithmeticActionMatrixSubmodule, ArithmeticActionImpl, integrableOnGtNorm, hi])
  exact ⟨j, ⟨p, s⟩, canonical_heights_iff_matrix_submodule_action.2 ⟨v, i, hp, hs, hi⟩⟩

lemma matrix_submodule_iff (h : MatrixSubmoduleConditionMatrixSubmoduleAction γ st op matrixSubmoduleCenterInvariant J M) (t : T) :
    (∀ (j : matrixSubmoduleCenterInvariant) (s : LstCardFactorial J M), bindCanonicalHeights γ st op j s ≠ some t) ↔ ∀ v i, st v i ≠ some (some t) := by
  simp only [ne_eq, ← not_exists, matrix_submodule_iff_matrix_submodule_action h]

lemma exists_matrix_submodule (h : MatrixSubmoduleConditionMatrixSubmoduleAction γ st op matrixSubmoduleCenterInvariant J M) {t : T} (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : matrixSubmoduleCenterInvariant × LstCardFactorial J M, bindCanonicalHeights γ st op s.1 s.2 = some t := by
  obtain ⟨p, hp, hu⟩ := ht
  obtain ⟨j, s, hs⟩ := (matrix_submodule_iff_matrix_submodule_action h t).2 ⟨_, _, hp⟩
  refine ⟨(j, s), hs, fun s' hs' => ?_⟩
  obtain ⟨v, i, c1, c2, c3Impl⟩ := canonical_heights_iff_matrix_submodule_action.1 hs
  obtain ⟨v', i', d1, d2, d3⟩ := canonical_heights_iff_matrix_submodule_action.1 hs'
  cases (hu (v, i) c3Impl).trans (hu (v', i') d3).symm
  exact s_identity_matrix_submodule_action h d1 d2 c1 c2

lemma matrix_submodule_bound (h : MatrixSubmoduleConditionMatrixSubmoduleAction γ st op matrixSubmoduleCenterInvariant J M) {A : Type} (S : A → T) :
    #{s : matrixSubmoduleCenterInvariant × LstCardFactorial J M | ∃ t, bindCanonicalHeights γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton' (fun (p : X × Λ) (s : matrixSubmoduleCenterInvariant × LstCardFactorial J M) => equivFinMatrixSubmodule γ st op s.1 s.2.1 = some p.1 ∧
    canonicalHeightsPowerEstimates (ArithmeticActionMatrixSubmodule st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_) fun p _ s hs s' hs' => ?_
  · obtain ⟨t, ht⟩ := (mem_filter.1 hs).2
    obtain ⟨v, i, c1, c2, c3Impl⟩ := canonical_heights_iff_matrix_submodule_action.1 ht
    exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, t, c3Impl⟩, c1, c2⟩
  · exact s_identity_matrix_submodule_action h hs.2.1 hs.2.2 hs'.2.1 hs'.2.2

lemma of_nat_eq_s (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
  Nat.mod_eq_of_lt (s.2.trans (Nat.lt_succ_of_le (Nat.mul_le_mul (sub_in_proof_enc_le_add_left (by omega)) (by cases b <;> simp [hγ]))))

def submoduleMatrixSubmoduleAction (st : X → Λ → Option (Option T)) (op : X → C → (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) (x : T → SubmoduleIdealMvPowerSeries l) (v : X) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ w : Λ → SubmoduleIdealMvPowerSeries l, adjoinEqTop (∀ i, IsSaturatedImpl x (st v i) (w i)) * ∏ c, op v c w

lemma elim_identity_matrix_submodule_action {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (hopImpl : ∀ v c, op v c = 1 ∨ 𝓜.RelativeInequalityAt Λ (op v c)) (x : T → SubmoduleIdealMvPowerSeries l) (j : matrixSubmoduleCenterInvariant) :
    submoduleArgsOps e cd J M γ (Sum.elim (elimCanonicalHeights e cd γ st op cl j) fun p => (bindCanonicalHeights γ st op j p.1).elim 0 x p.2) =
      ∏ p : LstCardFactorialArgsOps J M, (equivFinMatrixSubmodule γ st op j p).elim 1 (submoduleMatrixSubmoduleAction st op x) := by
  simp only [submoduleArgsOps, Sum.elim_inl, Sum.elim_inr, elimCanonicalHeights, bindCanonicalHeights, of_nat_eq_s hγ _ true, of_nat_eq_s hγ _ false]
  refine prod_congr rfl fun p _ => ?_
  rcases hp : equivFinMatrixSubmodule γ st op j p with _ | v
  · refine (subring_eq_is_saturated e cd (C := C) (fun _ => none) (fun _ => 1) (fun _ => none) (fun _ => none) hl hc h0
      (fun _ => .inl rfl) (by rintro (_ | _) <;> simp [ArithmeticActionImpl]) (by rintro (_ | _) <;> simp [ArithmeticActionImpl, integrableOnGtNorm]) (by simp)
      x).trans ?_
    simpa [IsSaturatedImpl, funext_iff] using sum_identity_bool (K := SubmoduleAddMonoidAlgebraFrame) (0 : Λ → SubmoduleIdealMvPowerSeries l) fun _ => 1
  · simp only [Option.elim_some, Option.bind_some]
    exact subring_eq_is_saturated e cd (st v) (op v) (fun s : Fin (2 ^ p.1.1 * γ) => canonicalHeightsPowerEstimates (ArithmeticActionMatrixSubmodule st op v false) s)
      (fun s : Fin (2 ^ p.1.1 * 1) => canonicalHeightsPowerEstimates (ArithmeticActionMatrixSubmodule st op v true) s) hl hc h0 (hopImpl v) (canonical_heights_iff_isomorphic (dist_bound_le_cond_matrix_submodule_action hp false))
      (canonical_heights_iff_isomorphic (dist_bound_le_cond_matrix_submodule_action hp true)) (fun _ _ _ p q => Fin.ext (i_identity p q)) x

lemma matrix_submodule_eq_submodule (h : MatrixSubmoduleConditionMatrixSubmoduleAction γ st op matrixSubmoduleCenterInvariant J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (hopImpl : ∀ v c, op v c = 1 ∨ 𝓜.RelativeInequalityAt Λ (op v c)) (x : T → SubmoduleIdealMvPowerSeries l) :
    ∏ j : matrixSubmoduleCenterInvariant, submoduleArgsOps e cd J M γ (Sum.elim (elimCanonicalHeights e cd γ st op cl j) fun p => (bindCanonicalHeights γ st op j p.1).elim 0 x p.2) =
      ∏ v, submoduleMatrixSubmoduleAction st op x v := by
  simp only [elim_identity_matrix_submodule_action e cd hl hc h0 hγ hopImpl]
  rw [← Fintype.prod_prod_type']
  exact elim_eq_prod_power_estimates (fun q : matrixSubmoduleCenterInvariant × LstCardFactorialArgsOps J M => equivFinMatrixSubmodule γ st op q.1 q.2) _ fun v _ => h v

lemma dist_bound_eq_add : ∑ v, dist_bound_power_estimates (ArithmeticActionMatrixSubmodule st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [dist_bound_power_estimates, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib]
  rw [add_comm]
  congr!

lemma dist_bound_identity_matrix_submodule_action : ∑ v, dist_bound_power_estimates (ArithmeticActionMatrixSubmodule st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [dist_bound_power_estimates, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp [ArithmeticActionMatrixSubmodule, ArithmeticActionImpl, integrableOnGtNorm, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma card_bound_matrix_submodule_action {submoduleSlotsIdle submoduleMatrixSubmoduleSubmoduleCondition : Type} [Fintype submoduleSlotsIdle] {st : X → Λ → Option (Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card submoduleSlotsIdle + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine le_trans (card_le_card fun p hp => ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_image_le (s := univ) (f := fun o => (h o).choose)) _))
  obtain ⟨o | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨o, mem_univ _, ((h o).choose_spec.2 p ht).symm⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma dist_bound_le_card_matrix_submodule_action {Z : ℕ} (hγ : 1 ≤ γ) (hZImpl : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + dist_bound_power_estimates (ArithmeticActionMatrixSubmodule st op v true)) + dist_bound_power_estimates (ArithmeticActionMatrixSubmodule st op v false)) ≤ card X * (5 * Z * γ) := by
  refine sum_le_card_nsmul univ _ _ fun v _ => ?_
  have h1 : dist_bound_power_estimates (ArithmeticActionMatrixSubmodule st op v true) ≤ 2 * Z := (card_le_univ _).trans h
  have h2 : dist_bound_power_estimates (ArithmeticActionMatrixSubmodule st op v false) ≤ 2 * Z := (card_le_univ _).trans h
  nlinarith [Nat.mul_le_mul_left γ h1, Nat.mul_le_mul_right Z hγ, Nat.mul_le_mul_left γ hZImpl]

end
end ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
