-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.AddBound

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ}

lemma submodule_card_sum_fin_eq_sum_range_extend_injective {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, CompCondition (g · k)) (Φ : (K → F) → SubmoduleAddMonoidAlgebraFrame)
    (hΦ : ∀ x, SignTypeExactsCondition (Φ x) := by submoduleArgComp) : HasSubmoduleBound (8 * 2 ^ card K) fun x => Φ (g x) := (submodule_card_arg_tag K Φ hΦ).comp hg
lemma submodule_gt_lie_subalgebra_lie_span {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, CompCondition (f · k)) (hg : ∀ k, CompCondition (g · k)) :
    HasSubmoduleBound (card K) fun x => adjoinEqTop (f x = g x) :=
  (submodule_gt fun k => submodule_gt_arg_comp (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp) fun x => by
    simp only [funext_iff]
lemma succ_identity_sum_fin_eq_sum_range_extend_injective {n} (c : Fin (n + 1) → F) : normedFieldEqNorm c = (c 0).val + 2 * normedFieldEqNorm fun i => c i.succ := by
  simp only [sum_identity, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
  congr 1; exact sum_congr rfl fun i _ => by ring
lemma a_identity_sum_fin_eq_sum_range_extend_injective {n k} {a : Fin n → F} (h : normedFieldEqNorm a = k) : a = valuationLeOne n k :=
  injective_in_proof (by rw [k_identity (h ▸ pow_strict_bound a), h])

lemma submodule_gt_add_sum_fin_eq_sum_range_extend_injective (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, CompCondition (a · i)) → (∀ i, CompCondition (b · i)) → (∀ i, CompCondition (c · i)) → CompCondition ci →
    HasSubmoduleBound (257 * n + 1) fun x => adjoinEqTop (normedFieldEqNorm (c x) = normedFieldEqNorm (a x) + normedFieldEqNorm (b x) + (ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => submodule_in_proof_const (submodule_gt_arg_comp hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [sum_identity]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : CompCondition fun x : ι ⊕ Unit → F => x (.inr ()) := CompCondition.exists_arithmetic_abelian_heights _
    refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host (submodule_card_sum_fin_eq_sum_range_extend_injective (K := Fin 5) (g := fun x => ![a (fun j => x (.inl j)) 0,
      b (fun j => x (.inl j)) 0, c (fun j => x (.inl j)) 0, ci fun j => x (.inl j), x (.inr ())]) (fun k => by
        fin_cases k
        exacts [(ha 0).support_eq_algebra_map Sum.inl, (hb 0).support_eq_algebra_map Sum.inl, (hc 0).support_eq_algebra_map Sum.inl, hi.support_eq_algebra_map Sum.inl, v])
      fun w => adjoinEqTop ((w 2).val + 2 * (w 4).val = (w 0).val + (w 1).val + (w 3).val))
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (c := fun x i => c (fun j => x (.inl j)) i.succ) (fun i => (ha _).support_eq_algebra_map Sum.inl)
        (fun i => (hb _).support_eq_algebra_map Sum.inl) (fun i => (hc _).support_eq_algebra_map Sum.inl) v))
      (fun x _ => a x 0 * b x 0 + a x 0 * ci x + b x 0 * ci x) fun x u => ?_) (by simp; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, succ_identity_sum_fin_eq_sum_range_extend_injective (a x), succ_identity_sum_fin_eq_sum_range_extend_injective (b x), succ_identity_sum_fin_eq_sum_range_extend_injective (c x), funext_iff,
      Unique.forall_iff]
    simp
    generalize (normedFieldEqNorm fun i => a x i.succ) = A, (normedFieldEqNorm fun i => b x i.succ) = B, (normedFieldEqNorm fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, ci x = i, u () = y, c x 0 = z
    have k : ∀ p q i y : F, y = p * q + p * i + q * i ↔ y.val = (p.val + q.val + i.val) / 2 := by decide
    have := ZMod.val_lt z
    rw [k]; omega

lemma submodule_gt_sum [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, CompCondition (a · j i)) (ho : ∀ i, CompCondition (o · i)) :
    HasSubmoduleBound (300 * (card J + 1) * (w + 1)) fun x => adjoinEqTop (normedFieldEqNorm (o x) = ∑ j, normedFieldEqNorm (a x j)) := by
  have key : ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin w → F) (o : (ι → F) → Fin w → F),
      (∀ j i, CompCondition (a · j i)) → (∀ i, CompCondition (o · i)) →
      HasSubmoduleBound (300 * (#S + 1) * (w + 1)) fun x => adjoinEqTop (normedFieldEqNorm (o x) = ∑ j ∈ S, normedFieldEqNorm (a x j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun ι _ a o ha ho => (submodule_gt_add_sum_fin_eq_sum_range_extend_injective w ho ho ho (CompCondition.const 0)).mono (by simp; omega) fun x =>
        propext_exacts_eq (by simp)
    | insert j S hj ih =>
      intro ι _ a o ha ho
      refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host (ih (ι ⊕ Fin w) (fun x => a fun i => x (.inl i)) (fun x i => x (.inr i))
        (fun j i => (ha j i).support_eq_algebra_map Sum.inl) fun i => CompCondition.exists_arithmetic_abelian_heights _) (submodule_gt_add_sum_fin_eq_sum_range_extend_injective w (fun i => (ha j i).support_eq_algebra_map Sum.inl)
        (fun i => CompCondition.exists_arithmetic_abelian_heights (.inr i)) (fun i => (ho i).support_eq_algebra_map Sum.inl) (CompCondition.const 0)))
        (fun x => valuationLeOne w (∑ j ∈ S, normedFieldEqNorm (a x j))) fun x u => ?_) (by simp [hj]; nlinarith)
      simp only [Sum.elim_inl, Sum.elim_inr, sum_insert hj, ZMod.val_zero, add_zero]
      refine ⟨fun h => ⟨a_identity_sum_fin_eq_sum_range_extend_injective h.1, by rw [h.2, h.1]⟩, fun h => ?_⟩
      have := pow_strict_bound (o x)
      have e : normedFieldEqNorm u = _ := h.1 ▸ k_identity (by omega)
      exact ⟨e, by rw [h.2, ← e]⟩
  exact key univ ι a o ha ho

def mv_polynomial_identity_sign_type_acc {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma sum_fin_eq_sum_range_sum_subset_eq {n w} (h : n ≤ w) (a : Fin n → F) : normedFieldEqNorm (mv_polynomial_identity_sign_type_acc w a) = normedFieldEqNorm a := by
  rw [sum_identity, sum_identity, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range,
    ← sum_subset (range_mono h) fun i _ hi => by simp at hi; simp [mv_polynomial_identity_sign_type_acc, hi.not_gt]]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp [mv_polynomial_identity_sign_type_acc, this, this.trans_le h]
lemma const_gt [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, CompCondition (a · i)) (i) :
    CompCondition fun x => mv_polynomial_identity_sign_type_acc w (a x) i := CompCondition.dite_true_dite_false_gt (fun _ => h _) fun _ => CompCondition.const _

lemma submodule_gt_sparse_compaction {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (hvImpl : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : HasSubmoduleBound s fun x : ι ⊕ G × Fin w → F => adjoinEqTop (∀ g, normedFieldEqNorm (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : HasSubmoduleBound s' fun x : ι ⊕ G × Fin w → F => adjoinEqTop (p (fun i => x (.inl i)) fun g => normedFieldEqNorm fun i => x (.inr (g, i)))) :
    HasSubmoduleBound (card G * w + (s + s')) fun x => adjoinEqTop (p x (v x)) := by
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host h h') (fun x k => valuationLeOne w (v x k.1) k.2) fun x u => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨funext fun k => congrFun (a_identity_sum_fin_eq_sum_range_extend_injective (h.1 k.1)) k.2, by simpa only [h.1] using h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  simpa only [k_identity (hvImpl ..), implies_true, true_and] using h

lemma submodule_gt_nonempty [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, CompCondition (a · j k)) (ho : ∀ j k, CompCondition (o · j k))
    (hg : ∀ j k, CompCondition (g · j k)) : HasSubmoduleBound (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => adjoinEqTop (∀ j, o x j = g x (a x j)) := by
  refine (cons_mv_polynomial ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id) (fun x => Sum.elim (o x) (g x))
    (by simpa) (by rintro (j | j) k; exacts [ha _ _, CompCondition.const _])
    (by rintro (j | j) k; exacts [ho _ _, hg _ _])).mono (by simp) fun x => propext_exacts_eq
    ⟨fun H j => H (.inl j) (.inr _) rfl, fun H => ?_⟩
  rintro (j | j) (j' | j') e <;> simp at e ⊢ <;> simp [H, e]

lemma submodule_gt_add_bound_sum_fin_eq_sum_range_extend_injective {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F} (ha : ∀ j, CompCondition (act · j))
    (hJImpl : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    HasSubmoduleBound (20 * (card J + 1) * (w + 1)) fun x => adjoinEqTop (add_bound_sum_product_formulas (act x · = 1) (card J) ≤ n) := by
  have v : ∀ t, CompCondition fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => CompCondition.exists_arithmetic_abelian_heights _
  have hc : ∀ (p : J → Prop) t, normedFieldEqNorm (valuationLeOne (w + 1) (add_bound_sum_product_formulas p t)) = add_bound_sum_product_formulas p t := fun p t =>
    k_identity ((card_le_univ _).trans_lt hJImpl)
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host (submodule_gt_add_bound (fun j => (ha j).support_eq_algebra_map Sum.inl) fun t k => v (t, k))
    (DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.submodule_gt_const (w + 1) (fun k => v (.last _, k)) (fun k => CompCondition.const (valuationLeOne (w + 1) n k))
      (CompCondition.const 1) (CompCondition.const 1))) (fun x p => valuationLeOne (w + 1) (add_bound_sum_product_formulas (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, true_iff, k_identity hn, ← le_iff_lt_or_eq]
  refine ⟨fun h => ⟨funext fun p => congrFun (injective_in_proof ((h.1 p.1).trans (hc _ _).symm)) p.2,
    (h.1 (.last _)).ge.trans h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc (act x · = 1) t, (hc (act x · = 1) _).le.trans h⟩

lemma submodule_gt_sum_fin_eq_sum_range_extend_injective {ι : Type} {a b c e : (ι → F) → F} (ha : CompCondition a) (hb : CompCondition b) (hc : CompCondition c) (he : CompCondition e)
    (p : F → F → F → F → Prop) : HasSubmoduleBound 128 fun x => adjoinEqTop (p (a x) (b x) (c x) (e x)) :=
  submodule_card_sum_fin_eq_sum_range_extend_injective (K := Bool × Bool) (g := fun x k => cond k.1 (cond k.2 (a x) (b x)) (cond k.2 (c x) (e x)))
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun u => adjoinEqTop (p (u (true, true)) (u (true, false)) (u (false, true))
      (u (false, false)))
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma unfold_exacts_eq_sum_fin_eq_sum_range_extend_injective (h : ∀ j, S j → v j = v' j) : submoduleGtAct S v = submoduleGtAct S v' := funext fun i => by
  unfold submoduleGtAct; split_ifs with q
  exacts [h _ q.choose_spec.1, rfl]
lemma unfold_extend_iff_eq {K : Type} (v : J → K → F) (i k) : submoduleGtAct S v i k = submoduleGtAct S (v · k) i := by
  unfold submoduleGtAct; split_ifs <;> rfl
lemma p_iff {p : Prop} : (adjoinEqTop p : F) = 1 ↔ p := by by_cases p <;> simp [*]
end
lemma extend_iff {α β : Type} (s : α ↪ β) (f g : α → F) : (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔
    ∀ a, f a = g a := by rw [← funext_iff, (Function.extend_injective s.injective 0).eq_iff, funext_iff]
lemma extend_gt {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    CompCondition fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := CompCondition.dite_true_dite_false_gt (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .const _

lemma submodule_gt_elim_sum_fin_eq_sum_range_extend_injective {D : Type} {Φ : (D ⊕ ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : HasSubmoduleBound s Φ) (d : D → F) :
    HasSubmoduleBound (s + 2) fun x => Φ (Sum.elim d x) := by
  have z : CompCondition fun x : ι ⊕ Unit → F => x (.inr ()) := CompCondition.exists_arithmetic_abelian_heights _
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_card ((submodule_gt_arg_comp z z z fun a _ _ => a = 0).mul (h.comp
    (g := fun x => Sum.elim d fun i => x (.inl i)) ?_))) (by simp; omega)) fun x => ?_
  · rintro (i | i); exacts [CompCondition.const _, CompCondition.exists_arithmetic_abelian_heights _]
  · simpa [funext_iff, Unique.forall_iff] using (sum_identity_bool (0 : Unit → F) fun _ => Φ (Sum.elim d x)).symm

lemma pow_ge (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt (2 * a) (r := 2) one_lt_two).eventually_lt_const one_pos
  obtain ⟨b₀, h⟩ := Filter.eventually_atTop.1 this
  refine ⟨b₀ + κ + 2, fun b hb => ?_⟩
  have := (div_lt_one (by positivity)).1 (h b (by omega))
  refine le_trans ?_ (by exact_mod_cast this.le : b ^ (2 * a) ≤ 2 ^ b)
  rw [pow_mul]; gcongr; nlinarith [(by omega : κ + 2 ≤ b)]

lemma submodule_identity_sum_fin_eq_sum_range_extend_injective {Φ Ψ : (ι → F) → SubmoduleAddMonoidAlgebraFrame} {b : (ι → F) → F} (hb : CompCondition b) (h : HasSubmoduleBound s Φ) (h' : HasSubmoduleBound s' Ψ) :
    HasSubmoduleBound (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x :=
  submodule_in_proof_const ((act_out_matrix _ _ _ _ hb h).mul (act_out_matrix _ _ _ _ (hb.map fun a => adjoinEqTop (a ≠ 1)) h')) fun x => by
    by_cases q : b x = 1 <;> simp [q]

lemma submodule_in_proof_sum_fin_eq_sum_range_extend_injective (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then adjoinEqTop p else adjoinEqTop q : SubmoduleAddMonoidAlgebraFrame) = adjoinEqTop ((c → p) ∧ (¬ c → q)) := by by_cases c <;> simp [*]
lemma submodule_submodule_card_sum_fin_eq_sum_range_extend_injective {A : ℕ} {Φ : (ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : MvPolynomialInlCarrier A Φ) (hΦ : ∀ x, SignTypeExactsCondition (Φ x) := by submoduleArgComp) :
    HasSubmoduleBound (8 * 2 ^ A) Φ := by
  obtain ⟨s, a, b⟩ := h
  exact submodule_in_proof_arg_comp (submodule_in_proof_const (submodule_card_sum_fin_eq_sum_range_extend_injective (K := s) (fun k => .exists_arithmetic_abelian_heights k.1)
    (fun u => Φ fun i => if h : i ∈ s then u ⟨i, h⟩ else 0) fun _ => hΦ _)
    fun x => b _ _ fun i h => by simp [h]) (by simp; gcongr)
lemma extend_identity {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ y, adjoinEqTop (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) :=
  (Fintype.sum_of_injective _ (Function.extend_injective e.injective 0) _ _ (fun y h => by
    rw [value_eq_zero_convex_hull_perimeters fun z => h ⟨y ∘ e, funext fun p => ?_⟩, zero_mul]
    by_cases q : ∃ a, e a = p
    exacts [by obtain ⟨a, rfl⟩ := q; exact e.injective.extend_apply .., (Function.extend_apply' _ _ _ q).trans (z p q).symm])
    fun y => by rw [indep_in_proof_tactic_sign_type, if_pos, one_mul]; exact fun p q => Function.extend_apply' _ _ _ q).symm

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def logLeNatAbs (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma sum_eq_elim {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := inl_eq_sum f
lemma a_identity_sparse_compaction (a : F) : a = 0 ∨ a = 1 := by revert a; decide

end
end ArithmeticProofFramework.DyadicCycleBound
