-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpaceOffIdentity
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T s s' : ℕ}

lemma card_gt_exists_card_valuation_condition {B : Type} [Fintype B] {p : (BinaryVector T → ι ⊕ B → F) → Prop} {q : (BinaryVector T → ι → F) → Prop}
    (h : SubalgebraVal s fun x => adjoinEqTop (p x)) (f : (BinaryVector T → ι → F) → BinaryVector T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : SubalgebraVal (card B + s) fun x => adjoinEqTop (q x) :=
  submodule_arg (elim_gt_arg_tag h) le_rfl fun x => (DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.sum_eq_count_p _ (e x)).symm

lemma add_gt_inl_elim_inl {p q : (BinaryVector T → ι → F) → Prop} (h : SubalgebraVal s fun x => adjoinEqTop (p x)) (h' : SubalgebraVal s' fun x => adjoinEqTop (q x)) :
    SubalgebraVal (s + s') fun x => adjoinEqTop (p x ∧ q x) :=
  submodule_arg (matrix_identity_arg_tag h h') le_rfl fun _ => submodule_eq_mul _ _

lemma subalgebra_gt_prod {J : Type} [Fintype J] {Θ : J → (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : ∀ j, SubalgebraVal s (Θ j)) :
    SubalgebraVal (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, SubalgebraVal (#S * s) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact submodule_arg (matrix_in_proof_add_bound.loc (one_gt (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih =>
      exact submodule_arg (matrix_identity_arg_tag (h j) ih) (by rw [card_insert_of_notMem hj]; linarith) fun _ => prod_insert hj
  exact key univ

lemma card_gt_inl_elim_inl {J : Type} [Fintype J] {p : J → (BinaryVector T → ι → F) → Prop} (h : ∀ j, SubalgebraVal s fun x => adjoinEqTop (p j x)) :
    SubalgebraVal (card J * s) fun x => adjoinEqTop (∀ j, p j x) :=
  submodule_arg (subalgebra_gt_prod h) le_rfl fun _ => submodule_eq_prod _

lemma subalgebra_in_proof_powerset_single {p : (ι → F) → Prop} (h : HasSubmoduleBound s fun x => adjoinEqTop (p x)) :
    SubalgebraVal s fun x : BinaryVector T → ι → F => adjoinEqTop (∀ g, p (x g)) :=
  submodule_arg (matrix_in_proof_add_bound.loc h) le_rfl fun _ => submodule_eq_prod _

lemma add_gt_powerset_single {p : (BinaryVector T × ι → F) → Prop} (h : HasSubmoduleBound s fun x => adjoinEqTop (p x)) :
    SubalgebraVal s fun x : BinaryVector T → ι → F => adjoinEqTop (∀ g, p fun q => x (g + q.1) q.2) :=
  submodule_arg (prod_gt_arg_tag h) le_rfl fun _ => submodule_eq_prod _

def powersetSingle (f : BinaryVector T → ℕ) (S : Finset (Fin T)) (g : BinaryVector T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma powerset_single_identity_powerset_single (f : BinaryVector T → ℕ) (g : BinaryVector T) : powersetSingle f ∅ g = f g := by simp [powersetSingle]

omit [Val] in
lemma powerset_single_identity (f : BinaryVector T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : BinaryVector T) :
    powersetSingle f (insert i S) g = powersetSingle f S g + powersetSingle f S (g + Pi.single i 1) := by
  rw [powersetSingle, sum_powerset_insert hi]
  refine congrArg _ (sum_congr rfl fun U hU => ?_)
  rw [sum_insert fun h => hi (mem_powerset.1 hU h), add_assoc]

omit [Val] in
lemma powerset_single_eq_sum (f : BinaryVector T → ℕ) (g : BinaryVector T) : powersetSingle f univ g = ∑ g', f g' := by
  have val : ∀ (U : Finset (Fin T)) (k : Fin T), (∑ i ∈ U, Pi.single i 1 : BinaryVector T) k = if k ∈ U then 1 else 0 :=
    fun U k => by simp [Finset.sum_apply, Pi.single_apply]
  have inj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, Pi.single i 1 := fun U U' h => by
    ext k
    have := congrFun (add_left_cancel h) k
    rw [val, val] at this
    by_cases h1 : k ∈ U <;> by_cases h2 : k ∈ U' <;> simp_all
  rw [powersetSingle, powerset_univ]
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp⟩).sum_comp f

lemma powerset_single_gt {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, CompCondition (a · i)) → (∀ i, CompCondition (o · i)) → SubalgebraVal (#S * (7 * w + 1) + w) fun x : BinaryVector T → ι → F =>
      adjoinEqTop (∀ g, normedFieldEqNorm (o (x g)) = powersetSingle (fun g => normedFieldEqNorm (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine submodule_arg (subalgebra_in_proof_powerset_single (submodule_gt_lie_subalgebra_lie_span ho ha)) (by simp) fun x => propext_exacts_eq ?_
    simp only [powerset_single_identity_powerset_single, injective_in_proof.eq_iff]
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have add := submodule_gt_add w (ι := BinaryVector T × (ι ⊕ Fin w)) (a := fun x k => x (0, .inr k))
      (b := fun x k => x (Pi.single i 1, .inr k)) (c := fun x => o fun j => x (0, .inl j))
      (fun _ => CompCondition.exists_arithmetic_abelian_heights _) (fun _ => CompCondition.exists_arithmetic_abelian_heights _) (fun k => (ho k).support_eq_algebra_map fun j => ((0 : BinaryVector T), Sum.inl j)) (CompCondition.const 0)
    refine submodule_arg (card_gt_exists_card_valuation_condition (add_gt_inl_elim_inl (ih (a := fun x => a fun j => x (.inl j)) (o := fun x k => x (.inr k))
      (fun k => (ha k).support_eq_algebra_map Sum.inl) fun _ => CompCondition.exists_arithmetic_abelian_heights _) (add_gt_powerset_single add))
      (fun x g => valuationLeOne w (powersetSingle (fun g => normedFieldEqNorm (a (x g))) S g)) fun x b => ?_) ?_ fun _ => rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero, powerset_single_identity _ hi]
      refine ⟨fun h => ⟨funext fun g => a_identity_sum_fin_eq_sum_range_extend_injective (h.1 g), fun g => by rw [h.2, h.1, h.1]⟩, fun h => ?_⟩
      have hb : ∀ g, normedFieldEqNorm (b g) = powersetSingle (fun g => normedFieldEqNorm (a (x g))) S g := fun g => by
        have := pow_strict_bound (o (x g))
        rw [h.1]; exact k_identity (by rw [h.2] at this; omega)
      exact ⟨hb, fun g => by rw [h.2, ← hb, ← hb]⟩
    · rw [card_insert_of_notMem hi, Fintype.card_fin]; linarith

lemma sum_gt_sum_product_formulas [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (ho : ∀ i, CompCondition (o · i)) :
    SubalgebraVal (T * (7 * w + 1) + w) fun x : BinaryVector T → ι → F => adjoinEqTop (∀ g, normedFieldEqNorm (o (x g)) = ∑ g', normedFieldEqNorm (a (x g'))) :=
  submodule_arg (powerset_single_gt univ ha ho) (by simp) fun x => by simp only [powerset_single_eq_sum]

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma sum_identity_powerset_single (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter (· ≤ j)) (g := vr) (by simp),
    sum_subtype (p := (· ≤ j)) _ (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) _).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma submodule_gt_sum_powerset_single [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, CompCondition (y · c i)) (ho : ∀ k i, CompCondition (o · k i)) : HasSubmoduleBound (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      adjoinEqTop (∀ k, normedFieldEqNorm (o x k) = ∑ c : {c // vr c = k}, normedFieldEqNorm (y x c)) := by
  refine (HasSubmoduleBound.prod_mem_card fun k => submodule_gt_sum_star_cast_gt_condition_mono (J := {c // vr c = k}) (fun c => hy c.1) (ho k)).mono (le_of_eq ?_)
    fun x => prod_identity _
  have : ∑ k, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv vr)
  simp only [add_assoc, ← mul_sum, sum_add_distrib, ← sum_mul, this]
  simp [mul_add]

lemma submodule_gt_sum_sum_product_formulas [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, CompCondition (y · c i)) (ho : ∀ k i, CompCondition (o · k i)) :
    HasSubmoduleBound (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      adjoinEqTop (∀ j, normedFieldEqNorm (o x j) = ∑ c with vr c ≤ j, normedFieldEqNorm (y x c)) := by
  have tree := fun j : Fin r => submodule_in_proof_arg_comp (s' := 1000 * (r * (w + 1) + w + 1))
    (submodule_gt_sum_star_cast_gt_condition_mono (ι := ι ⊕ Fin r × Fin w) (J := {k // k ≤ j}) (a := fun x k i => x (.inr (k.1, i)))
      (fun _ _ => CompCondition.exists_arithmetic_abelian_heights _) fun i => (ho j i).support_eq_algebra_map Sum.inl) (by
        gcongr; exact (Fintype.card_subtype_le _).trans (by simp))
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host (submodule_gt_sum_powerset_single vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
    (fun c i => (hy c i).support_eq_algebra_map Sum.inl) fun _ _ => CompCondition.exists_arithmetic_abelian_heights _) (submodule_gt tree))
    (fun x p => valuationLeOne w (∑ c : {c // vr c = p.1}, normedFieldEqNorm (y x c)) p.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← sum_identity_powerset_single]
    refine ⟨fun h => ⟨funext fun p => congrFun (a_identity_sum_fin_eq_sum_range_extend_injective (h.1 p.1)) p.2, fun j => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ k, normedFieldEqNorm (fun i => b (k, i)) = ∑ c : {c // vr c = k}, normedFieldEqNorm (y x c) := fun k => by
      rw [h.1]
      refine k_identity (k := ∑ c : {c // vr c = k}, normedFieldEqNorm (y x c)) (lt_of_le_of_lt ?_ (pow_strict_bound (o x k)))
      rw [h.2]
      exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, normedFieldEqNorm (y x c))
        (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
    exact ⟨hb, fun j => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w)]

lemma sum_gt_powerset_single [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, CompCondition (y · c i)) (ho : ∀ k i, CompCondition (o · k i)) :
    SubalgebraVal (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : BinaryVector T → ι → F =>
      adjoinEqTop (∀ j g, normedFieldEqNorm (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, normedFieldEqNorm (y (x g') c)) := by
  refine submodule_arg (card_gt_exists_card_valuation_condition (add_gt_inl_elim_inl
    (subalgebra_in_proof_powerset_single (submodule_gt_sum_sum_product_formulas vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
      (fun c i => (hy c i).support_eq_algebra_map Sum.inl) fun _ _ => CompCondition.exists_arithmetic_abelian_heights _))
    (card_gt_inl_elim_inl fun j : Fin r => sum_gt_sum_product_formulas (ι := ι ⊕ Fin r × Fin w) (a := fun x i => x (.inr (j, i)))
      (fun _ => CompCondition.exists_arithmetic_abelian_heights _) fun i => (ho j i).support_eq_algebra_map Sum.inl))
    (fun x g p => valuationLeOne w (∑ c with vr c ≤ p.1, normedFieldEqNorm (y (x g) c)) p.2) fun x b => ?_) ?_ fun _ => rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun h => ⟨funext₂ fun g p => congrFun (a_identity_sum_fin_eq_sum_range_extend_injective (h.1 g p.1)) p.2, fun j g => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ g j, normedFieldEqNorm (fun i => b g (j, i)) = ∑ c with vr c ≤ j, normedFieldEqNorm (y (x g) c) := fun g j => by
      rw [h.1]
      refine k_identity (k := ∑ c with vr c ≤ j, normedFieldEqNorm (y (x g) c)) (lt_of_le_of_lt ?_ (pow_strict_bound (o (x g) j)))
      rw [h.2]
      exact single_le_sum (f := fun g' => ∑ c with vr c ≤ j, normedFieldEqNorm (y (x g') c)) (fun _ _ => Nat.zero_le _)
        (mem_univ g)
    exact ⟨hb, fun j g => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w)]

end
end ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpaceOffIdentity
