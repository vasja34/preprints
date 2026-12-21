-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.Matrix

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation

variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : FamNodeData P B G)

theorem hq_eq {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hq' : q <;> simp [h, hq']

theorem mul_identity_node_mul_single {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r} (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp [h, hp', hq']

theorem mul_identity_convex_hull_perimeters {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hq' : q <;> simp [h, hq']

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem ZXCondition.loc_univ [Fintype V'] {S : FamImpl B Z' W' V' X'} {T : FamImpl B Z W V X} {y' : V' → P} {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : ProdCoeSortConditionProdCoeSortLoc y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : ZXCondition S y' T y := by
  classical
  refine ZXCondition.z_x_condition_y_trans (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) ((Loc.inl_mem_inr univ (L := fun v x _ => a v (x v))
    fun v _ => ProdCoeSortCondition.det_log (p := y' v) fun x x' _ _ h _ => by rw [h v rfl]).mul (Loc.subst hg)) fun z w x => ?_
  rw [h, det_identity_eq_mul]; simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem ZXCondition.inr_inv_fun_on [Nonempty Z'] {S : FamImpl B Z' W' V' X'} {T : FamImpl B Z W V X} {y' : V' → P} {y : V → P}
    (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K} (hK : Loc y' y K)
    (h : ∀ z w x, S z w x = if ∀ b, z b ∈ D b then detIdentityProdCoeSortLoc K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    ZXCondition S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b z _ => if z ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← fam_z_eq_ker_range]
  funext z w x
  simp only [h, famZ, kerRange, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  rw [sum_eq_single (fun b => j b (z b)) (fun z' _ hz => ?_) (by simp)]
  · by_cases hD : ∀ b, z b ∈ D b
    · rw [ite_eq_left hD, ite_eq_left fun b => (hj b).leftInvOn_invFunOn (hD b),
        ite_eq_left fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    · rw [ite_eq_right hD]
      split_ifs with h1 h2
      · exact absurd (fun b => h1 b ▸ Function.invFunOn_mem (h2 b)) hD
      · simp
      · rfl
  · split_ifs with h1 h2
    · exact absurd (funext fun b => by rw [← h1 b, Function.invFunOn_eq (h2 b)]) hz
    · simp
    · rfl

def lab (node : A → B) (ArithmeticActionDenCondition : B → Finset M) : FamImpl B M Unit A fun _ => M := fun z _ x => open Classical in
  if (∀ b, z b ∈ ArithmeticActionDenCondition b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem lab_ne_zero (node : A → B) {ArithmeticActionDenCondition : B → Finset M} (h : ∀ b, (ArithmeticActionDenCondition b).Nonempty) : lab node ArithmeticActionDenCondition ≠ 0 := by
  choose z hz using h
  exact iff_ne_iff_zero_apply.2 ⟨z, default, fun a => z (node a), by simp [lab, hz]⟩

theorem node_lab (T : FamImpl B Z W V X) (node : A → B) (ArithmeticActionDenCondition : B → Finset M) (y : V ⊕ A → P) :
    ZXCondition (T.famSetoidMembership node ArithmeticActionDenCondition) y (famTrans T (lab node ArithmeticActionDenCondition)) y :=
  ZXCondition.z_x_condition_y (.refl _) (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => mul_identity_convex_hull_perimeters Iff.rfl

theorem lab_node (T : FamImpl B Z W V X) (node : A → B) (ArithmeticActionDenCondition : B → Finset M) (y : V ⊕ A → P) :
    ZXCondition (famTrans T (lab node ArithmeticActionDenCondition)) y (T.famSetoidMembership node ArithmeticActionDenCondition) y :=
  ZXCondition.z_x_condition_y (.refl _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (mul_identity_convex_hull_perimeters Iff.rfl).symm

theorem lab_node_node_mul_single {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {ArithmeticActionDenCondition : B → Finset M} {finiteSetNodeMulSingle : B → Finset M'} (h : ∀ b, (ArithmeticActionDenCondition b).card ≤ (finiteSetNodeMulSingle b).card) :
    ZXCondition (lab node ArithmeticActionDenCondition) pos (lab node finiteSetNodeMulSingle) pos := by
  classical
  choose j hm hj using fun b => (ArithmeticActionDenCondition b).finite_toSet.exists_injOn_of_encard_le (t := (finiteSetNodeMulSingle b : Set M'))
    (by simpa using h b)
  refine ZXCondition.inr_inv_fun_on j (fun b => ArithmeticActionDenCondition b) hj id ((Loc.inl_mem_inr univ
    (L := fun a (x : A → M) (_ : A → M') => if x a ∈ ArithmeticActionDenCondition (node a) then (1 : ℚ) else 0) fun a _ =>
    ProdCoeSortCondition.det_log (p := pos a) fun x x' _ _ h _ => by simp only [h a rfl]).mul
    (Loc.subst (ProdCoeSortConditionProdCoeSortLoc.key_mv_polynomial (h := id) (fun _ => rfl) fun a => j (node a)))) fun z w x => ?_
  rw [det_identity_eq_mul]
  simp only [lab, prod_ite_zero, prod_const_one, mem_univ, forall_const, mem_coe, id]
  by_cases hz : ∀ b, z b ∈ ArithmeticActionDenCondition b
  · have hz' : ∀ b, j b (z b) ∈ finiteSetNodeMulSingle b := fun b => hm b (hz b)
    simp only [hz, hz', implies_true, true_and, ite_true, ite_zero_mul_ite_zero, mul_one]
    refine hq_eq ⟨fun H => ⟨fun a => H a ▸ hz _, fun a => by rw [H a]⟩, fun H a => ?_⟩
    exact hj _ (H.1 a) (hz _) (H.2 a)
  · simp [hz]

theorem lab_gt_pos {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (ArithmeticActionDenCondition : B → Finset M)
    (finiteSetNodeMulSingle : B → Finset M') :
    ZXCondition (lab node fun b => ArithmeticActionDenCondition b ×ˢ finiteSetNodeMulSingle b) pos ((lab node ArithmeticActionDenCondition).kroneckerMapEqTrace (lab node finiteSetNodeMulSingle)) pos ∧
      ZXCondition ((lab node ArithmeticActionDenCondition).kroneckerMapEqTrace (lab node finiteSetNodeMulSingle)) pos (lab node fun b => ArithmeticActionDenCondition b ×ˢ finiteSetNodeMulSingle b) pos := by
  have key : ∀ z w w' x, (lab node fun b => ArithmeticActionDenCondition b ×ˢ finiteSetNodeMulSingle b) z w x = (lab node ArithmeticActionDenCondition).kroneckerMapEqTrace (lab node finiteSetNodeMulSingle) z w' x := by
    intro z w w' x
    refine mul_identity_node_mul_single ?_
    simp only [mem_product, Prod.ext_iff, forall_and]
    tauto
  exact ⟨ZXCondition.z_x_condition_y (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => key ..,
    ZXCondition.z_x_condition_y (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (key ..).symm⟩

def univNodeMulSingle (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem false_identity {b : B} {z : B → Bool} : (∀ b', z b' ∈ univNodeMulSingle b b') ↔ ∀ b', b' ≠ b → z b' = false :=
  forall_congr' fun b' => by by_cases h : b' = b <;> simp [univNodeMulSingle, h]

theorem fam_gt_pos (node : A → B) (pos : A → P) (b : B) :
    ZXCondition (FamImpl.famComapSubmodule b {a // node a = b}) (fun a => pos a) (lab node (univNodeMulSingle b)) pos := by
  refine ZXCondition.z_x_condition_y (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' H => ?_) fun z _ x => ?_
  · by_cases h : node a = b
    · simp only [h, dite_true]; exact H ⟨a, h⟩ rfl
    · simp only [h, dite_false]
  · simp only [FamImpl.famComapSubmodule, lab, false_identity, Equiv.refl_apply]
    refine hq_eq (and_congr_right fun hz => ⟨fun H a => ?_, fun H a => ?_⟩)
    · by_cases h : node a = b
      · simp only [h, dite_true]; exact H ⟨a, h⟩
      · simp only [h, dite_false]; exact (hz _ h).symm
    · simpa only [a.2, dite_true] using H a

theorem lab_gt_pos_node_mul_single (node : A → B) (pos : A → P) (b : B) :
    ZXCondition (lab node (univNodeMulSingle b)) pos (FamImpl.famComapSubmodule b {a // node a = b}) fun a => pos a := by
  classical
  refine ZXCondition.loc_univ (.refl _) id (fun a x => if node a ≠ b → x = false then 1 else 0)
    (ProdCoeSortConditionProdCoeSortLoc.key_mv_polynomial (h := Subtype.val) (fun _ => rfl) fun _ => id) fun z _ x => ?_
  simp only [FamImpl.famComapSubmodule, lab, false_identity, Equiv.refl_apply, prod_ite_zero, prod_const_one, mem_univ,
    forall_const, id]
  refine mul_identity_node_mul_single ?_
  refine ⟨fun ⟨hz, H⟩ => ⟨fun a h => (H a).trans (hz _ h), hz, fun a => (H a).trans (by rw [a.2])⟩,
    fun ⟨H, hz, H'⟩ => ⟨hz, fun a => ?_⟩⟩
  by_cases h : node a = b
  · rw [h]; exact H' ⟨a, h⟩
  · rw [H a h, hz _ h]

theorem a_le_b_node_mul_single {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  have hp : 0 < a - b := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ hp] at hn
  linarith [h n]

theorem log_identity_node_mul_single (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) : μ k = μ 2 / Real.log 2 * Real.log k := by
  have one : μ 1 = 0 := by have := mul 1 1 one_pos one_pos; rw [mul_one] at this; linarith
  have finrankEqSubmodule : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, mul _ _ (by positivity) ha, ih]; push_cast; ring
  have l2_impl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 ≤ μ 2 / Real.log 2 := div_nonneg (one ▸ mono 1 2 one_pos one_le_two) l2_impl.le
  have e2 : μ 2 = μ 2 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ l2_impl.ne').symm
  set c := μ 2 / Real.log 2
  have key : ∀ n : ℕ, ∃ j : ℕ, j * μ 2 ≤ n * μ k ∧ n * μ k ≤ (j + 1) * μ 2 ∧
      j * Real.log 2 ≤ n * Real.log k ∧ n * Real.log k ≤ (j + 1) * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hk n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    set j := Nat.log 2 (k ^ n)
    have a1 := mono _ _ (by positivity) h1
    have a2 := mono _ _ (by positivity) h2
    have b1_impl := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1)
    have b2_impl := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h2)
    rw [finrankEqSubmodule _ _ two_pos, finrankEqSubmodule _ _ hk] at a1 a2
    push_cast at a2 b1_impl b2_impl
    rw [Real.log_pow, Real.log_pow] at b1_impl b2_impl
    push_cast at b2_impl
    exact ⟨j, a1, a2, b1_impl, b2_impl⟩
  refine le_antisymm (a_le_b_node_mul_single (C := μ 2) fun n => ?_) (a_le_b_node_mul_single (C := μ 2) fun n => ?_)
  · obtain ⟨j, -, a2, b1_impl, -⟩ := key n
    have := mul_le_mul_of_nonneg_left b1_impl hc
    rw [e2] at a2 ⊢; linarith
  · obtain ⟨j, a1, -, -, b2_impl⟩ := key n
    have := mul_le_mul_of_nonneg_left b2_impl hc
    rw [e2] at a1 ⊢; linarith

def univSupNodeMulSingle (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem univ_sup_identity_node_mul_single (m : B → ℕ) (b : B) : (univSupNodeMulSingle m b).card = m b := by simp [univSupNodeMulSingle]

theorem lab_identity_node_mul_single {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {ArithmeticActionDenCondition : B → Finset M} {finiteSetNodeMulSingle : B → Finset M'} (h : ∀ b, (ArithmeticActionDenCondition b).card = (finiteSetNodeMulSingle b).card) :
    ψ.val (lab node ArithmeticActionDenCondition) pos = ψ.val (lab node finiteSetNodeMulSingle) pos :=
  support_monomial_eq_step ψ (lab_node_node_mul_single node pos fun b => (h b).le) (lab_node_node_mul_single node pos fun b => (h b).ge)

theorem lab_eq_node (node : A → B) (pos : A → P) {ArithmeticActionDenCondition : B → Finset M} (hM : ∀ b, (ArithmeticActionDenCondition b).Nonempty) :
    ψ.val (lab node ArithmeticActionDenCondition) pos = ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (ArithmeticActionDenCondition b).card := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b₀⟩⟩
  · rw [sum_of_isEmpty]
    refine le_antisymm ((value_nonneg_le ψ ?_).trans (value_eq_zero_lim_default ψ 1 Empty.elim).le) (value_nonneg_labelled_tensor ..)
    refine ZXCondition.z_x_condition_y_trans (fun b => isEmptyElim b) (fun _ _ => id) (fun _ _ _ => 1) Loc.ack_membership fun z w x => ?_
    have : IsEmpty A := node.isEmpty
    simp [lab, detIdentityProdCoeSortLoc, submoduleMemSubring, FamImpl.famLabelledTensors]
  have : Nonempty M := ⟨(hM b₀).choose⟩
  let lam : (B → ℕ) → ℝ := fun m => ψ.val (lab node (univSupNodeMulSingle m)) pos
  have ne : ∀ {m : B → ℕ}, (∀ b, 0 < m b) → lab node (univSupNodeMulSingle m) ≠ 0 := fun h =>
    lab_ne_zero node fun b => card_pos.1 (by rw [univ_sup_identity_node_mul_single]; exact h b)
  have mul : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) → lam (m * m') = lam m + lam m' := fun m m' h h' => by
    rw [← ψ.mul pos (ne h) (ne h'), ← support_monomial_eq_step ψ (lab_gt_pos ..).1 (lab_gt_pos ..).2]
    exact lab_identity_node_mul_single ψ node pos fun b => by simp [univ_sup_identity_node_mul_single]
  have mono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    value_nonneg_le ψ (lab_node_node_mul_single node pos fun b => by simpa only [univ_sup_identity_node_mul_single] using h b)
  have pos1 : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < Pi.mulSingle (M := fun _ => ℕ) b k b' := fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs; exacts [hk, one_pos]
  have single : ∀ b k, 0 < k → lam (Pi.mulSingle b k) =
      ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := fun b k hk => by
    have := log_identity_node_mul_single (fun k => lam (Pi.mulSingle b k))
      (fun a a' ha ha' => by rw [Pi.mulSingle_mul]; exact mul _ _ (pos1 b a ha) (pos1 b a' ha'))
      (fun a a' _ h => mono _ _ (Pi.mulSingle_le_mulSingle.2 h)) hk
    rw [this, FamNodeData.I, support_monomial_eq_step ψ (fam_gt_pos node pos b) (lab_gt_pos_node_mul_single node pos b)]
    congr 2
    refine lab_identity_node_mul_single ψ node pos fun b' => ?_
    rw [univ_sup_identity_node_mul_single, Pi.mulSingle_apply, univNodeMulSingle]
    split_ifs <;> simp
  have all : ∀ (m : B → ℕ), (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) = ∑ b ∈ s, lam (Pi.mulSingle b (m b)) := fun m hm s => by
    induction s using Finset.induction_on with
    | empty =>
      have := mul 1 1 (fun _ => one_pos) fun _ => one_pos
      rw [mul_one] at this
      rw [prod_empty, sum_empty]; linarith
    | insert b s hb ih =>
      rw [prod_insert hb, sum_insert hb, mul _ _ (pos1 b _ (hm b)), ih]
      intro b'
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => pos1 i _ (hm i) b'
  have := all (fun b => (ArithmeticActionDenCondition b).card) (fun b => card_pos.2 (hM b)) univ
  rw [Finset.univ_prod_mulSingle] at this
  rw [lab_identity_node_mul_single ψ node pos fun b => (univ_sup_identity_node_mul_single (fun b => (ArithmeticActionDenCondition b).card) b).symm]
  exact this.trans (sum_congr rfl fun b _ => single b _ (card_pos.2 (hM b)))

theorem node_identity {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (ArithmeticActionDenCondition : B → Finset M) (hM : ∀ b, (ArithmeticActionDenCondition b).Nonempty) :
    ψ.val (T.famSetoidMembership node ArithmeticActionDenCondition) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (ArithmeticActionDenCondition b).card := by
  rw [support_monomial_eq_step ψ (node_lab ..) (lab_node ..), fam_eq_add ψ h0 (lab_ne_zero node hM), lab_eq_node ψ node pos hM]

theorem pos_nonneg (b : B) (pos : A → P) : 0 ≤ ψ.I b pos := div_nonneg (value_nonneg_labelled_tensor ..) (Real.log_pos one_lt_two).le

theorem pos_bound_decidable_eq {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (value_nonneg_le ψ ?_) (Real.log_pos one_lt_two).le
  refine ZXCondition.z_x_condition_y_trans (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (Loc.inl_mem_inr univ
    (L := fun a (x' : A' → Bool) (x : A → Bool) => if x' a = x (f a) then (1 : ℚ) else 0) fun a _ =>
    ProdCoeSortCondition.det_log (p := pos (f a)) fun x x' _ _ h h' => by simp only [h a rfl, h' (f a) rfl]) fun z w x => ?_
  simp only [detIdentityProdCoeSortLoc, prod_const_one, one_mul, Equiv.refl_apply]
  rw [sum_eq_single (fun _ => z b) (fun x' _ hx => ?_) (by simp)]
  · simp only [FamImpl.famComapSubmodule, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one,
      implies_true, and_true]
    exact hq_eq and_comm
  · rw [FamImpl.famComapSubmodule, ite_eq_right fun h => hx (funext h.2), mul_zero]

theorem pos_identity {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  refine le_antisymm (pos_bound_decidable_eq ψ b pos f) ?_
  have := pos_bound_decidable_eq ψ b (pos ∘ f) g
  rwa [Function.comp_assoc, hg.comp_eq_id, Function.comp_id] at this

theorem pos_bound_tensor_valuation {F : TensorValuation P} (hF : ψ.StrictDerivationCondition F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos := by
  rcases isEmpty_or_nonempty A with _ | ⟨⟨a₀⟩⟩
  · rw [TensorValuation.g, F.const _ _ fun u => isEmptyElim u, zero_div]
    exact pos_nonneg ..
  refine div_le_div_of_nonneg_right ((hF _ pos).symm.trans_le ?_) (Real.log_pos one_lt_two).le
  have : equalityTensor (A := Bool) (univ : Finset A) = (FamImpl.famComapSubmodule b A).fderivEqMul (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [FamImpl.fderivEqMul, prod_const_one, one_mul]
    rw [sum_eq_single (Pi.single b (x a₀)) (fun z _ hz => ?_) (by simp)]
    · simp only [equalityTensor, FamImpl.famComapSubmodule, mem_univ, forall_const, Pi.single_eq_same]
      exact hq_eq ⟨fun h => ⟨fun b' hb => Pi.single_eq_of_ne hb _, fun a => h a a₀⟩,
        fun h u v => (h.2 u).trans (h.2 v).symm⟩
    · refine ite_eq_right fun h => hz (funext fun b' => ?_)
      by_cases hb : b' = b
      · rw [hb, Pi.single_eq_same, h.2 a₀]
      · rw [Pi.single_eq_of_ne hb, h.1 b' hb]; rfl
  rw [this]
  exact fam_bound ..

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
