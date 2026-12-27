-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ImpIntermediateField
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.GateOneLeTwo

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

section
variable {V K : Type} [CommRing K]

def rowCoordinates (row : Bool) (a b : Bool → V) : Fin 4 → V := ![a true, cond row b a false, b true, cond row a b false]

lemma prod_four_eq_prod_bool_pairs (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (condSide row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, condSide] <;> ring

def cutAndInteriorCoordinates (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma cut_and_interior_coordinates_apply (row sd b c : Bool) (cut int : Bool → V) :
    cutAndInteriorCoordinates row cut int (condValCondition (condSide row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma sum_over_cut_and_interior_coordinates [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (cutAndInteriorCoordinates row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun q : (Bool → V) × (Bool → V) => cutAndInteriorCoordinates row q.1 q.2) ?_ _ _ fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2 ⟨fun u => (fun t => u (condValCondition (condSide row false !t) !row),
    fun sd => u (condValCondition (condSide row sd true) row)), fun q => ?_, fun u => ?_⟩
  · ext t <;> simp [cut_and_interior_coordinates_apply]
  · ext e; cases row <;> fin_cases e <;> rfl

lemma sum_over_option_assignments {A B : Type} [Fintype V] [Fintype A] [Fintype B] (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q o => o.elim q.1 fun p => q.2 p.1 p.2, fun z => (z none, fun a b => z (some (a, b))),
    fun _ => rfl, fun z => by ext (_ | _) <;> rfl⟩ _ _ fun _ => rfl

lemma exists_encoding_supported_assignments {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (TwoNegPosLieSubalgebraData : O → Prop)
    (h : card {o // TwoNegPosLieSubalgebraData o} = card M) : ∃ fractionRingAlgebraMap : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ TwoNegPosLieSubalgebraData o → z o = 0) → ∑ z, f z = ∑ θ : M → V, f fun o => (fractionRingAlgebraMap o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  refine ⟨fun o => if c : TwoNegPosLieSubalgebraData o then some (e ⟨o, c⟩) else none, fun f hf => ?_⟩
  refine (Fintype.sum_of_injective (fun (θ : M → V) o => (if c : TwoNegPosLieSubalgebraData o then some (e ⟨o, c⟩) else none).elim 0 θ)
    (fun θ θ' k => funext fun m => ?_) _ _ (fun z hz => ?_) fun _ => rfl).symm
  · simpa [(e.symm m).2] using congrFun k (e.symm m).1
  · by_contra hNeInProof
    refine hz ⟨fun m => z (e.symm m).1, funext fun o => ?_⟩
    by_cases c : TwoNegPosLieSubalgebraData o
    · simp [c]
    · simp [c, hf z hNeInProof o c]

lemma prod_sum_eq_sum_prod_of_unique_support {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') : ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases e : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c, v, hc⟩ := e
    have matrix_le_pow_norm_flags : ∀ c' v', c' ≠ c → Φ c' v' = 0 := fun c' v' n => by_contra fun k => n (h _ _ _ _ k hc)
    rw [Fintype.sum_eq_single c fun c' n => prod_eq_zero (mem_univ v₀) (matrix_le_pow_norm_flags c' v₀ n)]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c fun c' n => matrix_le_pow_norm_flags c' v n
  · push Not at e
    rw [prod_eq_zero (mem_univ v₀) (by simp [e]), sum_eq_zero fun c _ => prod_eq_zero (mem_univ v₀) (e c v₀)]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool} {ψ : (Fin 4 → Fin 4 → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame}

def ElimRowCondition (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame, (∀ sd, GateCondition D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (condSide row sd p.1) p.2) θ)

lemma ElimRowCondition.mono {s' : ℕ} (h : ElimRowCondition D j s row M ψ) (hs : s ≤ s') : ElimRowCondition D j s' row M ψ :=
  let ⟨B, h1, h2⟩ := h; ⟨B, fun sd => (h1 sd).mono hs, h2⟩

lemma ElimRowCondition.inl_gt (h : ElimRowCondition D j s row M ψ) :
    GateCondition D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → SubmoduleIdealMvPowerSeries l => ψ fun v t => a (v, t) := by
  obtain ⟨B, h1, h2⟩ := h
  have side := fun sd => (h1 sd).comp (κ := Fin 4 × Fin 4 ⊕ M)
    (t := fun y => Sum.elim (fun p => y (.inl (condSide row sd p.1, p.2))) fun m => y (.inr m))
    (by rintro (p | m) <;> exact ElimConditionGateOneLeTwo.exists_arithmetic_abelian_heights _)
  exact ((GateCondition.inl_mem_inr side).mpr_in_proof.mono (by simp)).congr fun a => h2 _

lemma ElimRowCondition.row_in_proof_sums_over_cut_and_interior_coordinates (h : GateCondition D j s fun a : Fin 4 × Fin 4 → SubmoduleIdealMvPowerSeries l => ψ fun v t => a (v, t)) (hM : card M = 8) :
    ElimRowCondition D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  let z : Fin 4 → Fin 4 → Bool × Fin 4 ⊕ M := fun v t =>
    rowCoordinates row (fun b => Sum.inl (b, t)) (fun b => Sum.inr (q (b, t))) v
  refine ⟨fun sd w => cond sd (adjoinEqTop (∀ m, w (.inr m) = w (.inl (q.symm m)))) (ψ fun v t => w (z v t)), ?_, fun x => ?_⟩
  · rintro (_ | _)
    · exact (h.comp (t := fun w p => w (z p.1 p.2)) fun _ => ElimConditionGateOneLeTwo.exists_arithmetic_abelian_heights _).mono (by omega)
    · exact (GateCondition.eq Sum.inr fun m => Sum.inl (q.symm m)).mono (by rw [hM]; omega)
  · simp only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr, ← funext_iff, sum_identity_bool]
    congr 1; funext v t
    cases row <;> fin_cases v <;> simp [z, rowCoordinates, condSide]

abbrev ElimSumsOverCutAndInteriorCoordinates := Option (Fin 4 ⊕ Bool × Fin 5)
def idealSpan {W : Type} (θ : W) (x : Fin 4 → W) (u : Bool → Fin 5 → W) : ElimSumsOverCutAndInteriorCoordinates → W :=
  fun o => o.elim θ (Sum.elim x fun p => u p.1 p.2)
def isPullbackSpecSumsOverCutAndInteriorCoordinates (B : Fin 4 → (ElimSumsOverCutAndInteriorCoordinates → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) (x : Fin 4 → Fin 4 → SubmoduleIdealMvPowerSeries l) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ θ, ∑ u : Fin 4 → Fin 5 → SubmoduleIdealMvPowerSeries l, ∏ v, B v (idealSpan θ (x v) fun c => u (condValCondition v c))

def rowIdealSpan (B : Fin 4 → (ElimSumsOverCutAndInteriorCoordinates → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) (row sd : Bool) (x : Bool × Fin 4 → SubmoduleIdealMvPowerSeries l)
    (z : Option (Bool × Fin 5) → SubmoduleIdealMvPowerSeries l) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ i : Fin 5 → SubmoduleIdealMvPowerSeries l, ∏ b, B (condSide row sd b)
    (idealSpan (z none) (fun t => x (b, t)) fun c => if c = row then i else fun q => z (some (b == sd, q)))

variable {B : Fin 4 → (ElimSumsOverCutAndInteriorCoordinates → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame}

omit [Val] in
lemma row_identity_sums_over_cut_and_interior_coordinates (row : Bool) (x : Fin 4 → Fin 4 → SubmoduleIdealMvPowerSeries l) :
    isPullbackSpecSumsOverCutAndInteriorCoordinates B x = ∑ z, ∏ sd, rowIdealSpan B row sd (fun p => x (condSide row sd p.1) p.2) z := by
  simp only [isPullbackSpecSumsOverCutAndInteriorCoordinates, sum_over_cut_and_interior_coordinates row, prod_four_eq_prod_bool_pairs row, cut_and_interior_coordinates_apply]
  exact (sum_over_option_assignments _).trans (sum_congr rfl fun z _ => sum_identity_cond_false fun sd (i : Fin 5 → SubmoduleIdealMvPowerSeries l) =>
    ∏ b, B (condSide row sd b) (idealSpan (z none) (x (condSide row sd b)) fun c =>
      if c = row then i else fun q => z (some (b == sd, q))))

lemma row_gt_sums_over_cut_and_interior_coordinates (hB : ∀ v, GateCondition D j s (B v)) (fractionRingAlgebraMap : Option (Bool × Fin 5) → Option M) (row sd : Bool) :
    GateCondition D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → SubmoduleIdealMvPowerSeries l =>
      rowIdealSpan B row sd (fun p => a (.inl p)) fun o => (fractionRingAlgebraMap o).elim 0 fun m => a (.inr m) := by
  have filterLocal := fun b => (hB (condSide row sd b)).comp (κ := (Bool × Fin 4 ⊕ M) ⊕ Fin 5)
    (t := fun y => idealSpan ((fractionRingAlgebraMap none).elim 0 fun m => y (.inl (.inr m))) (fun t => y (.inl (.inl (b, t))))
      fun c => if c = row then fun q => y (.inr q)
        else fun q => (fractionRingAlgebraMap (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m))) (by
      rintro (_ | t | ⟨c, q⟩)
      · exact ElimConditionGateOneLeTwo.opt _ _
      · exact ElimConditionGateOneLeTwo.exists_arithmetic_abelian_heights _
      · by_cases e : c = row <;> simp only [idealSpan, e, Option.elim_some, Sum.elim_inr, ite_true, ite_false]
        exacts [ElimConditionGateOneLeTwo.exists_arithmetic_abelian_heights _, ElimConditionGateOneLeTwo.opt _ _])
  exact ((GateCondition.inl_mem_inr filterLocal).mpr_in_proof.mono (by simp)).congr fun a => rfl

omit [Val] in
lemma value_eq_zero_sums_over_cut_and_interior_coordinates {aevalIffEqualityGadgets : Fin 5 → Prop} (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ aevalIffEqualityGadgets q → y (some (.inr (!row, q))) = 0)
    {x z} (h : rowIdealSpan B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ aevalIffEqualityGadgets q) : z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (prod_ne_zero_iff.1 hi (!t) (mem_univ _)) q hq
  simpa [idealSpan] using this

lemma ElimRowCondition.aeval_eq_range (hB : ∀ v, GateCondition D j s (B v)) (aevalIffEqualityGadgets : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ aevalIffEqualityGadgets q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, aevalIffEqualityGadgets p.2} = card M) :
    ElimRowCondition D j (5 * 2 ^ l + 2 * s) row M (isPullbackSpecSumsOverCutAndInteriorCoordinates B) := by
  obtain ⟨fractionRingAlgebraMap, hrd⟩ := exists_encoding_supported_assignments (V := SubmoduleIdealMvPowerSeries l) (K := SubmoduleAddMonoidAlgebraFrame) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, aevalIffEqualityGadgets p.2) (by convert hM)
  refine ⟨_, row_gt_sums_over_cut_and_interior_coordinates hB fractionRingAlgebraMap row, fun x => ?_⟩
  rw [row_identity_sums_over_cut_and_interior_coordinates row x, hrd]
  · rfl
  rintro z hz (_ | ⟨t, q⟩) ho
  · simp at ho
  · exact value_eq_zero_sums_over_cut_and_interior_coordinates h0 (prod_ne_zero_iff.1 hz false (mem_univ _)) t (by simpa using ho)

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
