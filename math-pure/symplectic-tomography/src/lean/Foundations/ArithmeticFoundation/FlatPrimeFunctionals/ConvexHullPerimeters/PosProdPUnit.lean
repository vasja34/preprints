-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.NodeMulSingle

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation

variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : FamNodeData P B G)

def algebraMapEqIsUnit {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem sum_eq_inl_pos_prod_p_unit {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)] (L : ∀ p, E p → R)
    (c : E (.inr ())) (h1 : L (.inr ()) c = 1) (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y = ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (algebraMapEqIsUnit y c) := by
  classical
  have inj : Function.Injective fun y : ∀ v, E (.inl v) => algebraMapEqIsUnit y c := fun y y' h =>
    funext fun v => congrFun h (.inl v)
  symm
  refine sum_of_injOn (fun y => algebraMapEqIsUnit y c) inj.injOn (fun _ _ => mem_univ _) (fun y _ hy => ?_) fun y _ => ?_
  · have : y (.inr ()) ≠ c := fun h => hy ⟨fun v => y (.inl v), mem_coe.2 (mem_univ _), by
      funext p; rcases p with v | ⟨⟨⟩⟩; exacts [rfl, h.symm]⟩
    rw [prod_eq_zero (mem_univ (Sum.inr ())) (h0 _ this), zero_mul]
  · rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), show L (.inr default) (algebraMapEqIsUnit y c _) = 1 from h1,
      mul_one]
    rfl

def flat (T : FamImpl B Z W V X) (x : ∀ p, SetoidMembership X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def polynomialPosProdPUnit {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, SetoidMembership X (fun _ : Unit => Λ) p → SetoidMembership Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem value_nonneg_polynomial_le (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)] {A : ∀ v, X v → Y v → Polynomial ℚ}
    {e : ℕ} {S : FamImpl B Z W V X} {T : FamImpl B Z W V Y} (h : ∀ z w, PolynomialCoeffCondition A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact value_nonneg_labelled_tensor ..
  have hd : PolynomialCoeffCondition (polynomialPosProdPUnit ((B → Z) × (B → W)) A) e (flat S) (flat T) := fun x i hi => by
    rw [sum_eq_inl_pos_prod_p_unit (fun p => polynomialPosProdPUnit _ A p (x p)) (x (.inr ())) (by simp [polynomialPosProdPUnit])
      fun b hb => by simp [polynomialPosProdPUnit, hb]]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := PolynomialCoeffCondition.sum_identity_rec_gt (polynomialPosProdPUnit ((B → Z) × (B → W)) A) e (.inl (Classical.arbitrary V))
  refine a_le_b_matrix D hG.le fun n => ?_
  obtain ⟨L, hL, hrel⟩ := hD n
  have hidImpl := fun j => hL j (.inr ()) Sum.inr_ne_inl (fun a b => if b = a then 1 else 0)
    fun _ _ => congrArg Polynomial.C (hq_eq Iff.rfl)
  have key : S.finrankEqSubmodule n = ∑ j, fun z w => applyTensorMaps (fun v => L j (.inl v)) (T.finrankEqSubmodule n z w) := by
    funext z w x
    have := congrFun (hrel _ _ hd) (algebraMapEqIsUnit x fun i => (fun b => z b i, fun b => w b i))
    simp only [Finset.sum_apply] at this ⊢
    refine this.trans (sum_congr rfl fun j _ => ?_)
    refine sum_eq_inl_pos_prod_p_unit (fun p => L j p (algebraMapEqIsUnit (E := fun p => Fin n → _) x _ p))
      (fun i => (fun b => z b i, fun b => w b i)) ?_ (fun b hb => ?_) _
    · rw [hidImpl]; exact prod_eq_one fun i _ => ite_eq_left rfl
    · rw [hidImpl]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have h1 : S.finrankEqSubmodule n ≠ 0 := value_ne_zero_lim_default (T := fun _ => S) fun _ => h0
  rw [← pow, ← pow, key]
  refine (infinite_place_le_log_height ψ hG _ y (fun j hj => ψ.res y ⟨_, fun _ _ _ => rfl⟩ hj) (key ▸ h1)).trans_eq ?_
  rw [Fintype.card_fin]

variable {F : TensorValuation P}

theorem fam_eq_add_pos_prod_p_unit (hF : ψ.StrictDerivationCondition F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : FamImpl B Z W V X} (hT : T ≠ 0)
    {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => tensorKroneckerProduct (T z w) U : FamImpl B Z W V _) y = ψ.val T y + F.val (labelledTensor U y) := by
  have e : ψ.val (FamImpl.famLabelledTensors B U) y = F.val (labelledTensor U y) := hF U y
  rw [← e, ← ψ.mul y hT (fam_iff.2 hU)]
  exact support_monomial_eq_step ψ (ZXCondition.z_x_condition_y (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (ZXCondition.z_x_condition_y (Equiv.prodPUnit _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def univPosProdPUnit (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem univ_in_proof_pos_prod_p_unit (m : ℕ) [NeZero m] (b b' : B) : (univPosProdPUnit m b b').Nonempty := by
  unfold univPosProdPUnit; split_ifs <;> simp

theorem lab_eq_pos (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (lab (fun _ : A => b) (univPosProdPUnit m b)) pos = ψ.I b pos * Real.log m := by
  rw [lab_eq_node ψ _ pos (univ_in_proof_pos_prod_p_unit m b), sum_eq_single b (fun b' _ h => by simp [univPosProdPUnit, h]) (by simp)]
  congr 1
  · exact pos_identity ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩
  · simp [univPosProdPUnit]

theorem node_identity_pos_prod_p_unit {node : A → B} {ArithmeticActionDenCondition : B → Finset M} {z w x} (h : lab node ArithmeticActionDenCondition z w x ≠ 0) :
    (∀ b, z b ∈ ArithmeticActionDenCondition b) ∧ ∀ a, x a = z (node a) := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem elim_le_pos_pos_prod_p_unit (hG : 0 < G) (hF : ψ.StrictDerivationCondition F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  classical
  let y : Option A → P := fun o => o.elim q pos
  let S : Finset (Option A) := univ.map Function.Embedding.some
  have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
  let T : FamImpl B (Fin m) Unit (Option A) fun _ => Fin m := fun z w x =>
    lab (fun _ : A => b) (univPosProdPUnit m b) z w fun a => x (some a)
  have hT : ZXCondition T y (lab (fun _ : A => b) (univPosProdPUnit m b)) pos :=
    ZXCondition.z_x_condition_y (.refl _) id (ProdCoeSortConditionProdCoeSortLoc.key_mv_polynomial (h := some) (fun _ => rfl) fun _ => id) fun _ _ _ => rfl
  have hT0Impl : T ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := iff_ne_iff_zero_apply.1 (lab_ne_zero (fun _ : A => b) (univ_in_proof_pos_prod_p_unit m b))
    exact iff_ne_iff_zero_apply.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := rec_gt_identity (X := fun _ : Option A => Fin m) m S (by simp [S]) none (by simp [S])
    fun _ => id
  have mid := value_nonneg_polynomial_le ψ hG (S := fun z w => recGt S none (fun _ => id) (T z w)) (fun z w => hrel (T z w)
    fun x hx => hS.2 fun u => hS.2 fun v => by
      have := (node_identity_pos_prod_p_unit hx).2
      exact (this u).trans (this v).symm) y
  rw [fam_eq_add_pos_prod_p_unit ψ hF hT0Impl (ne_iff_arbitrary _), F.log_card_label_space_geometry, Fintype.card_fin, card_map, card_univ,
    F.le_antisymm_log_eq (y' := y) (by ext p; simp [S, y, Option.exists])] at mid
  have low : ZXCondition (fun z w => tensorKroneckerProduct (lab (fun _ : Option A => b) (univPosProdPUnit m b) z w) (equalityTensor (A := Fin m) S)) y
      (fun z w => recGt S none (fun _ => id) (T z w)) y := by
    refine ZXCondition.z_x_condition_y (.refl _) id (ProdCoeSortConditionProdCoeSortLoc.key_mv_polynomial (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => o.elim (0, a.1) fun _ => a) fun z w x => ?_
    simp only [tensorKroneckerProduct, recGt, T, lab, equalityTensor, hS, Option.forall, Option.elim, id, Equiv.refl_apply, ← ite_and]
    refine (mul_identity_node_mul_single ?_).symm
    refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, ?_, h4⟩, h2⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (h1 a).symm.trans (h4 a)
  have optionEquivLeftNeAeval := value_nonneg_le ψ low
  rw [fam_eq_add_pos_prod_p_unit ψ hF (lab_ne_zero _ (univ_in_proof_pos_prod_p_unit m b)) (ne_iff_arbitrary _), lab_eq_pos, F.log_card_label_space_geometry,
    Fintype.card_fin, F.le_antisymm_log_eq (y' := pos) (by ext p; simp [S, y])] at optionEquivLeftNeAeval
  have up := value_nonneg_le ψ hT
  rw [lab_eq_pos] at up
  linarith

theorem elim_le_pos (hG : 0 < G) (hF : ψ.StrictDerivationCondition F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  have l2_impl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_mul_le_mul_right (a_le_b_node_mul_single (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) l2_impl
  have h := elim_le_pos_pos_prod_p_unit ψ hG hF b pos q (2 ^ n)
  have h1 : Real.log (2 * Fintype.card A * 2 ^ n + 1 : ℕ) ≤ Real.log (2 * Fintype.card A + 1) + n * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    push_cast; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (F.value_nonneg_label_space_geometry fun o : Option A => o.elim q pos)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  linarith

theorem move (hF : ψ.StrictDerivationCondition F id id) [Nonempty M] (T : FamImpl B Z W V fun _ => M) (y : V → P) (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  by_cases h0 : T = 0
  · rw [h0, ψ.zero, ψ.zero, zero_add]
    exact mul_nonneg (F.value_nonneg_comap_submodule ..) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let y' : Option V → P := fun o => o.elim q y
  let H : (B → Z) → (B → W) → M → (Option V → M) → ℚ := fun z w a x =>
    T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨L, -, hrel⟩ := comap_identity_identity_labelled_tensors (X := fun _ : Option V => M) (some v) none (Option.some_ne_none v) a₀
  have i1_impl : ZXCondition T (Function.update y v q) (fun z w => comapIdentityProdConstOneEmpty none (H z w)) y' := by
    refine ZXCondition.z_x_condition_y (.refl _) id (g := fun x o => o.elim (a₀, x v) fun u => (Function.update x v a₀ u, a₀))
      (fun o x x' h => ?_) fun z w x => by simp [comapIdentityProdConstOneEmpty, H]
    rcases o with _ | u
    · simp only [Option.elim, h v (Function.update_self ..)]
    · by_cases hu : u = v
      · simp [hu]
      · simp only [Option.elim, Function.update_of_ne hu, h u (Function.update_of_ne hu ..)]
  have i2_impl : ZXCondition (fun z w => comapIdentityProdConstOneEmpty (some v) (H z w) : FamImpl B Z W _ _) y' T y := by
    refine ZXCondition.z_x_condition_y (.refl _) id (ProdCoeSortConditionProdCoeSortLoc.key_mv_polynomial (h := some) (fun _ => rfl)
      fun u (a : M × M) => if u = v then a.2 else a.1) fun z w x => ?_
    refine congrArg (T z w) (funext fun u => ?_)
    by_cases hu : u = v <;> simp [hu]
  have i3_impl : ZXCondition (fun z w => comapIdentityProdConstOneEmpty none (H z w) : FamImpl B Z W _ _) y'
      (fun z w => tensorKroneckerProduct (comapIdentityProdConstOneEmpty (some v) (H z w)) (equalityTensor (A := M) {some v, none})) y' :=
    ZXCondition.z_x_condition_trans ⟨_, fun z w => congrFun (hrel (H z w))⟩
  have h1 : (fun z w => comapIdentityProdConstOneEmpty (some v) (H z w) : FamImpl B Z W _ _) ≠ 0 := fun h => (i1_impl.trans i3_impl).lam_ne_zero h0 (by
    funext z w x; simp only [tensorKroneckerProduct, congrFun (congrFun h z) w, Pi.zero_apply, zero_mul])
  have := value_nonneg_le ψ (i1_impl.trans i3_impl)
  rw [fam_eq_add_pos_prod_p_unit ψ hF h1 (ne_iff_arbitrary _), F.log_card_decidable_eq] at this
  exact this.trans (add_le_add_left (value_nonneg_le ψ i2_impl) _)

theorem log_bound_label_space_geometry (hF : ψ.StrictDerivationCondition F id id) [Nonempty M] (T : FamImpl B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hvImpl ih =>
      have := move ψ hF T (s.piecewise y' y) v (y' v)
      rw [piecewise_eq_of_notMem _ _ _ hvImpl] at this
      rw [piecewise_insert, sum_insert hvImpl]
      linarith
  simpa using key univ

theorem pos_bound_reduce_order (hF : ψ.StrictDerivationCondition F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have l2_impl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have := log_bound_label_space_geometry ψ hF (FamImpl.famComapSubmodule b A) pos pos'
  rw [Fintype.card_bool, Nat.cast_ofNat] at this
  rw [FamNodeData.I, FamNodeData.I, div_le_iff₀ l2_impl, add_mul, div_mul_cancel₀ _ l2_impl.ne']
  exact this

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
