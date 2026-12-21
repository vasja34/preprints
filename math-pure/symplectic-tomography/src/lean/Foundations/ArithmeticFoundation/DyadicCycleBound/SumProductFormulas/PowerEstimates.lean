-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.IsSaturated

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid
set_option maxRecDepth 8000
section
variable {q N a b i j : ℕ}
lemma a_le_pow_sum_product_formulas (h : a ≤ q) : a ≤ q ^ 1 := by simpa
lemma pow_bound_in_proof_power_estimates (n) (h : a ≤ q ^ i) : a ^ n ≤ q ^ (i * n) := by rw [pow_mul]; gcongr
lemma a_le_pow_assumption (h : a ≤ N) : a ≤ N * q ^ 0 := by simpa
lemma mul_le_pow_power_estimates (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : a * b ≤ N * q ^ (i + j) := by
  rw [pow_add, ← mul_assoc]; gcongr
lemma mul_le_pow_sum_product_formulas (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : b * a ≤ N * q ^ (i + j) := mul_comm a b ▸ mul_le_pow_power_estimates h h'
lemma add_le_pow_power_estimates [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : b ≤ N * q ^ j) : a + b ≤ N * q ^ (i + j + 1) :=
  (add_le_add h h').trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (add_le_pow_inst_fintype_priority le_rfl le_rfl))
lemma a_le_pow_power_estimates [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : i ≤ j) : a ≤ N * q ^ j :=
  h.trans (Nat.mul_le_mul_left _ (pow_bound_in_proof_inst_fintype_priority h'))
end
syntax "pb" : tactic
macro_rules | `(tactic| pb) => `(tactic| first
  | with_reducible assumption | with_reducible exact le_rfl | exact a_le_pow_sum_product_formulas (by omega)
  | ((with_reducible apply add_le_pow_inst_fintype_priority) <;> pb) | ((with_reducible apply cast_matrix_inst_fintype_priority) <;> pb) | ((with_reducible apply pow_bound_in_proof_power_estimates); pb))
syntax "hEdge" : tactic
macro_rules | `(tactic| hEdge) => `(tactic| first
  | with_reducible assumption | exact a_le_pow_assumption (by omega) | ((with_reducible apply add_le_pow_power_estimates) <;> hEdge)
  | ((with_reducible apply mul_le_pow_power_estimates); (case h' => pb); hEdge) | ((with_reducible apply mul_le_pow_sum_product_formulas); (case h' => pb); hEdge))
macro "nb" : tactic => `(tactic| (apply a_le_pow_power_estimates; (case h => hEdge); omega))

variable {ι κ R N N' : Type} {s s' m S : ℕ}
lemma SubmoduleCard.le {g g' : (ι → F) → κ → F} (h : SubmoduleCard s g) (hs : s ≤ s') (e : ∀ x, g' x = g x) : SubmoduleCard s' g' := by
  rw [funext e]; exact submodule_in_proof_arg_comp h hs
lemma SubmoduleCard.support_eq_algebra_map {g : (ι → F) → κ → F} (h : SubmoduleCard s g) (r : ι → R) : SubmoduleCard s fun x => g fun i => x (r i) :=
  submodule_gt_ring h (Sum.map r id)
lemma SubmoduleCard.comp [Fintype κ] {g : (ι → F) → κ → F} {f : (κ → F) → R → F} (h : SubmoduleCard s g) (h' : SubmoduleCard s' f) :
    SubmoduleCard (card κ + (s + s')) fun x => f (g x) :=
  SubmoduleCard.use (h.support_eq_algebra_map (R := ι ⊕ R) .inl)
    (submodule_gt_ring h' (Sum.elim Sum.inr fun r => Sum.inl (Sum.inr r)) :)
lemma SubmoduleCard.product_submodules [Fintype N] {g : N → (ι → F) → κ → F} (h : ∀ j, SubmoduleCard s (g j)) :
    SubmoduleCard (card N * s) fun x (p : N × κ) => g p.1 x p.2 :=
  submodule_in_proof_const (submodule_gt fun j => submodule_gt_ring (h j) (Sum.map id (j, ·))) fun x => by simp [funext_iff]
lemma SubmoduleCard.submodule_card_power_estimates [Fintype κ] {g : (ι → F) → κ → F} (h : ∀ k, SubmoduleCard s fun x (_ : Unit) => g x k) :
    SubmoduleCard (card κ * s) g :=
  submodule_in_proof_const (submodule_gt fun k => submodule_gt_ring (h k) (Sum.map id fun _ => k)) fun x => by simp [funext_iff]
lemma SubmoduleCard.submodule_gt_power_estimates [Fintype κ] (r : κ → ι) (g : (κ → F) → F) :
    SubmoduleCard (16 * 2 ^ card κ) fun x (_ : Unit) => g fun k => x (r k) :=
  submodule_in_proof_arg_comp (submodule_gt_ring (submodule_card_arg_tag (κ ⊕ Unit) fun y => adjoinEqTop ((fun k => y (.inr k)) = fun _ => g fun k => y (.inl k)))
    (Sum.map r id)) (by simp [pow_succ]; omega)
lemma SubmoduleCard.submodule_gt_act {J V : Type} [Fintype J] [Fintype V] {σ n : ℕ} (h : card J + n ≤ 2 ^ σ) (act : J → ι)
    (val : J → V → ι) : SubmoduleCard (10 ^ 5 * (card J + n) * (card V + σ + 1) * (σ + 1) ^ 2)
      fun x (p : Fin n × V) => submoduleGtAct (fun j => x (act j) = 1) (fun j k => x (val j k)) p.1 p.2 :=
  submodule_in_proof_const (act_out_matrix_add_bound _ J V σ n _ _ _ h (fun j => CompCondition.exists_arithmetic_abelian_heights (Sum.inl (act j))) (fun j k => CompCondition.exists_arithmetic_abelian_heights (.inl (val j k)))
    fun i k => CompCondition.exists_arithmetic_abelian_heights (.inr (i, k))) fun x => by simp [funext_iff]

lemma DecCardCondition.sel_impl {Λ : Type} [Fintype Λ] {ν : (R → F) → N} {σ : Λ → (R → F) → N'} (h : DecCardCondition m S ν)
    (h' : ∀ i, DecCardCondition m S (σ i)) (sl : N → Option Λ) (g : N → Option N' → F) :
    SubmoduleCard ((card Λ + 1) * (2 * (m + S) + 16 * (2 ^ m) ^ 2)) fun ω (_ : Unit) => g (ν ω) ((sl (ν ω)).map (σ · ω)) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_gt (p := fun (o : Option Λ) x => sl (ν fun i => x (.inl i)) = o →
    x (.inr ()) = g (ν fun i => x (.inl i)) (o.map (σ · fun i => x (.inl i)))) fun o => ?_) (by simp; rfl))
    fun x => by simp [funext_iff, Unique.forall_iff]
  obtain ⟨I', _, μ', bIdentity, k1Impl, k2Impl, k3⟩ : DecCardCondition m S fun ω => o.map (σ · ω) := by
    cases o with
    | none => exact ⟨Empty, inferInstance, 0, fun _ => none, by simp, fun _ => rfl,
        submodule_in_proof_const one_gt fun _ => by simp [funext_iff]⟩
    | some i =>
      obtain ⟨I', _, μ', bIdentity, k1Impl, k2Impl, k3⟩ := h' i
      exact ⟨I', _, μ', fun u => some (bIdentity u), k1Impl, fun ω => congrArg some (k2Impl ω), k3⟩
  have := SubmoduleCard.use (h3.support_eq_algebra_map (R := R ⊕ Unit) .inl)
    (SubmoduleCard.use (k3.support_eq_algebra_map fun i => .inl (.inl i))
    (submodule_gt_ring (submodule_card_arg_tag ((Unit ⊕ I) ⊕ I') fun y => adjoinEqTop (sl (dec fun i => y (.inl (.inr i))) = o →
      y (.inl (.inl ())) = g (dec fun i => y (.inl (.inr i))) (bIdentity fun i => y (.inr i))))
      (Sum.map (Sum.map .inr id) id)))
  refine submodule_in_proof_const (submodule_in_proof_arg_comp this ?_) fun x => by simp only [h2, k2Impl]; rfl
  have := Nat.mul_le_mul (sub_in_proof_enc_le_add_left h1) (sub_in_proof_enc_le_add_left k1Impl)
  simp [pow_add, mul_assoc, sq]; omega

def canonicalHeightsPowerEstimates {J : Type} [Fintype J] (S : J → Prop) (i : ℕ) : Option J :=
  if h : ∃ j, S j ∧ finrankLeMinpoly S j = i then some h.choose else none
lemma canonical_heights_identity_power_estimates {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i) :
    submoduleGtAct S v i = (canonicalHeightsPowerEstimates S i).elim 0 v := by unfold submoduleGtAct canonicalHeightsPowerEstimates; split_ifs <;> rfl
lemma canonical_heights_iff {J : Type} [Fintype J] {S : J → Prop} {i j} : canonicalHeightsPowerEstimates S i = some j ↔ S j ∧ finrankLeMinpoly S j = i := by
  unfold canonicalHeightsPowerEstimates; split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg _ (i_eq_j h.choose_spec.1 e.1 (h.choose_spec.2.trans e.2.symm))⟩
  · simpa using fun a b => h ⟨j, a, b⟩
lemma value_eq_zero_power_estimates {A K : Type} [Fintype A] [Fintype K] (h : card A < 2 ^ card K) :
    ∃ e : Option A ↪ (K → F), e none = 0 := by
  obtain ⟨e⟩ : Nonempty (Option A ↪ (K → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨⟨fun o => e o - e none, fun a b h => by simpa using h⟩, sub_self _⟩
lemma elim_eq_prod_power_estimates {S C : Type} [Fintype S] [Fintype C] (o : S → Option C) (f : C → SubmoduleAddMonoidAlgebraFrame)
    (h : ∀ c, f c ≠ 1 → ∃! s, o s = some c) : ∏ s, (o s).elim 1 f = ∏ c, f c := by
  rw [prod_congr rfl (g := fun s => ∏ c, if o s = some c then f c else 1) fun s _ => by cases o s <;> simp, prod_comm]
  refine prod_congr rfl fun c _ => ?_
  by_cases q : f c = 1
  · simp [q]
  obtain ⟨s, a, b⟩ := h c q
  rw [Fintype.prod_eq_single s fun t e => if_neg fun r => e (b t r), if_pos a]
lemma sum_identity_power_estimates {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} {q : B → Prop} {f : A → SubmoduleAddMonoidAlgebraFrame} {g : B → SubmoduleAddMonoidAlgebraFrame} (φ : A → B)
    (h1 : ∀ a, p a → q (φ a) ∧ g (φ a) = f a) (h2 : ∀ a b, p a → p b → φ a = φ b → a = b)
    (h3 : ∀ b, q b → ∃ a, p a ∧ φ a = b) : ∑ a, adjoinEqTop (p a) * f a = ∑ b, adjoinEqTop (q b) * g b := by
  simp only [indep_in_proof_tactic_sign_type, ite_mul, one_mul, zero_mul, ← sum_filter]
  exact sum_bij (fun a _ => φ a) (fun a h => by simpa using (h1 a (by simpa using h)).1)
    (fun a h b h' => h2 a b (by simpa using h) (by simpa using h')) (fun b h => by simpa using h3 b (by simpa using h))
    fun a h => (h1 a (by simpa using h)).2.symm

def dist_bound_power_estimates {J : Type} [Fintype J] (S : J → Prop) : ℕ := #{j | S j}
lemma canonical_heights_iff_dist_bound {J : Type} [Fintype J] {S : J → Prop} {i} : canonicalHeightsPowerEstimates S i = none ↔ dist_bound_power_estimates S ≤ i := by
  rw [← not_lt, Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h hi => let ⟨j, a⟩ := n_identity_arg_comp hi; h j (canonical_heights_iff.2 a),
    fun h j a => h ((canonical_heights_iff.1 a).2 ▸ card_lt_card_equiv_fin_lt (canonical_heights_iff.1 a).1)⟩
lemma p_identity_power_estimates (p : Prop) : ((adjoinEqTop p : F) = 1) = p := propext (iff_a_identity.1 rfl)

end
end ArithmeticProofFramework.DyadicCycleBound
