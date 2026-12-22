-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.Trans

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation

variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : FamNodeData P B G)

theorem resolve_left_fam_z_le {S : FamImpl B Z' W' V' X'} {T : FamImpl B Z W V X} {y' : V' → P} {y : V → P} (h : ZXCondition S y' T y)
    (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  have h1 : famZ f κ c T ≠ 0 := fun h => h0 (by rw [h, ker_range_eq_zero])
  obtain ⟨-, -, x₀, -⟩ := iff_ne_iff_zero_apply.1 h1
  obtain ⟨s, α, β, L, rfl, rfl, H⟩ := hK.x_mem_c x₀
  refine le_trans ?_ (ψ.step _ (fam_z_trans f κ c T) h1)
  rw [← ψ.push α _ h0, ← ψ.push β _ h1]
  refine ψ.res _ ⟨L, fun z w x => H _ x⟩ ?_
  obtain ⟨z, w, x, hx⟩ := iff_ne_iff_zero_apply.1 h0
  exact iff_ne_iff_zero_apply.2 ⟨z, w, fun _ => x, hx⟩

def submoduleMemSubring (B : Type) (c : ℚ) : FamImpl B Unit Unit Empty fun _ => Unit := FamImpl.famLabelledTensors B fun _ => c

theorem value_eq_zero_lim_default (c : ℚ) (y : Empty → P) : ψ.val (submoduleMemSubring B c) y = 0 := ψ.rulesCondition _ _ fun u => u.elim

theorem z_x_condition_lim_default (T : FamImpl B Z W V X) (y : V → P) (y₀ : Empty → P) (z w x) :
    ZXCondition (submoduleMemSubring B (T z w x)) y₀ T y := by
  classical
  refine ZXCondition.trans ?_ (ZXCondition.fderiv_eq_mul (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  refine ZXCondition.z_x_condition_y (.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl) fun _ _ _ => ?_
  simp only [submoduleMemSubring, FamImpl.famLabelledTensors, FamImpl.fderivEqMul, prod_ite_zero, prod_const_one, mem_univ, forall_const, ← funext_iff]
  simp

open Classical in
def evalIdentityPostNode (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : FamImpl B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem t_eq_eval_identity (T : FamImpl B Z W V X) : T = ∑ i, evalIdentityPostNode i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [evalIdentityPostNode, Finset.sum_apply]

theorem z_x_condition_eval_identity (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (y₀ : Empty → P) :
    ZXCondition (evalIdentityPostNode i c) y (submoduleMemSubring B c) y₀ := by
  classical
  obtain ⟨z, w, x⟩ := i
  refine Or.inr ⟨fun b _ => z b, fun _ _ _ => (), fun b _ a => if a = w b then 1 else 0,
    fun a _ => ∏ v, if a v = x v then 1 else 0,
    Loc.inl_mem_inr _ fun v _ => ProdCoeSortCondition.det_log (p := y v) fun a a' _ _ h _ => by rw [h v rfl], ?_⟩
  funext z' w' x'
  simp only [evalIdentityPostNode, kerRange, detIdentityProdCoeSortLoc, famZ, submoduleMemSubring, FamImpl.famLabelledTensors, prod_ite_zero, prod_const_one, mem_univ, forall_const,
    ← funext_iff, Fintype.sum_unique, Prod.ext_iff, eq_comm (a := z)]
  by_cases hz : z' = z <;> by_cases hw : w' = w <;> by_cases hx : x' = x <;> simp [hz, hw, hx]

theorem value_nonneg_labelled_tensor (T : FamImpl B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases h0 : T = 0
  · rw [h0, ψ.zero]
  obtain ⟨z, w, x, h⟩ := iff_ne_iff_zero_apply.1 h0
  rw [← value_eq_zero_lim_default ψ (T z w x) Empty.elim]
  exact resolve_left_fam_z_le ψ (z_x_condition_lim_default T y _ z w x) (iff_ne_iff_zero_apply.2 ⟨default, default, default, h⟩)

theorem value_nonneg_le {S : FamImpl B Z' W' V' X'} {T : FamImpl B Z W V X} {y' : V' → P} {y : V → P} (h : ZXCondition S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact value_nonneg_labelled_tensor ψ T y
  · exact resolve_left_fam_z_le ψ h h0

theorem support_monomial_eq_step {S : FamImpl B Z' W' V' X'} {T : FamImpl B Z W V X} {y' : V' → P} {y : V → P} (h : ZXCondition S y' T y)
    (h' : ZXCondition T y S y') : ψ.val S y' = ψ.val T y := le_antisymm (value_nonneg_le ψ h) (value_nonneg_le ψ h')

theorem fam_bound (T : FamImpl B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (FamImpl.famLabelledTensors B (T.fderivEqMul u θ)) y ≤ ψ.val T y := value_nonneg_le ψ (ZXCondition.fderiv_eq_mul u θ)

theorem exp_bound_comap_submodule {ι : Type} (t : Finset ι) (T : ι → FamImpl B Z W V X) (y : V → P) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert i t hi ih =>
    rw [sum_insert hi] at h0 ⊢
    rw [card_insert_of_notMem hi]
    push_cast
    have ih' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self ..)
    have ht : 0 ≤ (t.card : ℝ) * e := by positivity
    by_cases h1 : T i = 0
    · rw [h1, zero_add] at h0 ⊢; linarith [ih' h0]
    by_cases h2 : ∑ i ∈ t, T i = 0
    · rw [h2, add_zero]; linarith [hi' h1]
    linarith [ψ.add y h1 h2 h0, ih' h2, hi' h1]

theorem infinite_place_le_log_height (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → FamImpl B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have key := exp_bound_comap_submodule ψ univ T y (Real.exp_pos (s / G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  have hc : (0 : ℝ) < Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with _ | _
    · simp at h0
    · exact_mod_cast Fintype.card_pos
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ _ hG.ne'] at key
  linarith

theorem valuation_le_mul_cat_ite_eq_left (hG : 0 < G) (T : FamImpl B Z W V X) (y : V → P) :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases h0 : T = 0
  · rw [h0, ψ.zero]; exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  have := infinite_place_le_log_height ψ hG (fun i => evalIdentityPostNode i (T i.1 i.2.1 i.2.2)) y (s := 0)
    (fun i _ => (value_nonneg_le ψ (z_x_condition_eval_identity i _ y Empty.elim)).trans (value_eq_zero_lim_default ψ _ _).le) (by rwa [← t_eq_eval_identity])
  rwa [← t_eq_eval_identity, zero_add] at this

theorem value_ne_zero_of_isomorphic {Y : V → Type} {S : FamImpl B Z W V X} {T : FamImpl B Z' W' V Y} (hS : S ≠ 0) (hT : T ≠ 0) :
    S.kroneckerMapEqTrace T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := iff_ne_iff_zero_apply.1 hS
  obtain ⟨z', w', b, hb⟩ := iff_ne_iff_zero_apply.1 hT
  exact iff_ne_iff_zero_apply.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), fun v => (a v, b v), mul_ne_zero ha hb⟩

theorem z_x_condition_fam_convex_hull_perimeters {Y : V → Type} [∀ v, Fintype (Y v)] (S : FamImpl B Z W V X) (T : FamImpl B Z' W' V Y) (y : V → P) :
    ZXCondition (S.kroneckerMapEqTrace T) y (famTrans S T) (Sum.elim y y) :=
  ZXCondition.z_x_condition_y (.refl _) id (g := fun a => linearIndependentIdentity (fun v => (a v).1) fun v => (a v).2)
    (fun v a a' H => by rcases v with v | v <;> simp [H v rfl]) fun _ _ _ => rfl

theorem z_x_condition_fam_lim_default {Y : V → Type} [∀ v, Fintype (Y v)] (S : FamImpl B Z W V X) (T : FamImpl B Z' W' V Y) (y : V → P) :
    ZXCondition (famTrans S T) (Sum.elim y y) (S.kroneckerMapEqTrace T) y :=
  ZXCondition.z_x_condition_y (.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v a a' H => by simp only [H (.inl v) rfl, H (.inr v) rfl]) fun _ _ _ => rfl

theorem z_x_condition_push (h : V → V') (T : FamImpl B Z W V X) (y : V' → P) : ZXCondition (T.push h) y T (y ∘ h) :=
  ZXCondition.z_x_condition_y (.refl _) id (ProdCoeSortConditionProdCoeSortLoc.key_mv_polynomial (h := h) (fun _ => rfl) fun v (a : ∀ v, X v) => a v) fun _ _ _ => rfl

theorem push_in_proof_loc (h : V → V') (T : FamImpl B Z W V X) (y : V' → P) : ZXCondition T (y ∘ h) (T.push h) y := by
  by_cases h0 : T = 0
  · exact Or.inl h0
  obtain ⟨-, -, x₀, -⟩ := iff_ne_iff_zero_apply.1 h0
  refine ZXCondition.z_x_condition_y (.refl _) id (g := fun a => cardBound h x₀ a) (fun v' a a' H => funext fun v => ?_) fun _ _ _ => ?_
  · by_cases hvImpl : h v = v'
    · simp only [cardBound, hvImpl, ite_true]; exact H v (congrArg y hvImpl)
    · simp only [cardBound, hvImpl, ite_false]
  · simp [FamImpl.push, ArithmeticProofFramework.push, cardBound]

theorem fam_eq_add {S : FamImpl B Z W V X} {T : FamImpl B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P) (y' : V' → P) :
    ψ.val (famTrans S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have l := push_in_proof_loc (Sum.inl : V → V ⊕ V') S (Sum.elim y y')
  have r := push_in_proof_loc (Sum.inr : V' → V ⊕ V') T (Sum.elim y y')
  have := ψ.mul (Sum.elim y y') (l.lam_ne_zero hS) (r.lam_ne_zero hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  refine Eq.trans (support_monomial_eq_step ψ ?_ ?_) this
  · exact (l.z_x_condition_fam.trans r.z_x_condition_fam_trans).trans (z_x_condition_fam_lim_default ..)
  · exact (z_x_condition_fam_convex_hull_perimeters ..).trans ((z_x_condition_push ..).z_x_condition_fam.trans (z_x_condition_push ..).z_x_condition_fam_trans)

def existsFamCard {n : ℕ} (T : Fin n → FamImpl B Z W V X) : FamImpl B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem value_ne_zero_lim_default {n : ℕ} {T : Fin n → FamImpl B Z W V X} (h : ∀ i, T i ≠ 0) : existsFamCard T ≠ 0 := by
  choose z w x hx using fun i => iff_ne_iff_zero_apply.1 (h i)
  exact iff_ne_iff_zero_apply.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem sum_identity_lim_default {n : ℕ} (T : Fin n → FamImpl B Z W V X) (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (existsFamCard T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    refine le_antisymm ?_ (value_nonneg_labelled_tensor ..)
    refine (value_nonneg_le ψ ?_).trans (value_eq_zero_lim_default ψ 1 Empty.elim).le
    exact ZXCondition.z_x_condition_y (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
      simp [existsFamCard, submoduleMemSubring, FamImpl.famLabelledTensors]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h i.succ, ← ψ.mul y (h 0) (value_ne_zero_lim_default fun i => h i.succ)]
    refine support_monomial_eq_step ψ ?_ ?_
    · refine ZXCondition.z_x_condition_y (Fin.consEquiv fun _ => Z).symm (fun w => (w 0, Fin.tail w))
        (ProdCoeSortConditionProdCoeSortLoc.key_mv_polynomial (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a)) fun _ _ _ => ?_
      simp only [existsFamCard, Fin.prod_univ_succ]; rfl
    · refine ZXCondition.z_x_condition_y (Fin.consEquiv fun _ => Z) (fun w => Fin.cons w.1 w.2)
        (ProdCoeSortConditionProdCoeSortLoc.key_mv_polynomial (h := id) (fun _ => rfl) fun v (a : X v × (Fin n → X v)) => Fin.cons a.1 a.2)
        fun _ _ _ => ?_
      simp only [existsFamCard, Fin.prod_univ_succ]; rfl

theorem pow (T : FamImpl B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.finrankEqSubmodule n) y = n * ψ.val T y := by
  by_cases h0 : T = 0
  · rcases n with _ | n
    · exact (sum_identity_lim_default ψ (fun _ : Fin 0 => T) Fin.elim0 y).trans (by simp)
    · have : T.finrankEqSubmodule (n + 1) = 0 := by funext z w x; simp [h0, FamImpl.finrankEqSubmodule]
      rw [this, h0, ψ.zero, ψ.zero, mul_zero]
  · exact (sum_identity_lim_default ψ (fun _ : Fin n => T) (fun _ => h0) y).trans (by simp)

theorem exists_lim_sig {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → FamNodeData P B G) : ∃ ψ : FamNodeData P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : FamImpl B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have lim : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : FamImpl B Z W V X) (y : V → P),
      ∃ a, Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 a) := fun T y => by
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun i => (Ψ i).val T y)
      (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => ⟨value_nonneg_labelled_tensor (Ψ i) T y, valuation_le_mul_cat_ite_eq_left (Ψ i) hG T y⟩)))
    exact ⟨a, ha⟩
  choose val lim using @lim
  have ex : ∀ {f : ι → ℝ} {a}, Tendsto f 𝒰 (𝓝 a) →
      Tendsto (fun i => Real.exp (f i / G)) 𝒰 (𝓝 (Real.exp (a / G))) := fun h => (h.div_const G).rexp
  refine ⟨⟨@val, fun y => ?_, fun y h h0 => ?_, fun y h h0 => ?_, fun y hS hT => ?_, fun h _ y h0 => ?_,
    fun T y h => ?_, fun y hS hT h => ?_⟩, @lim⟩
  · exact tendsto_nhds_unique (lim _ y) (by simp only [FamNodeData.zero]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).res y h h0
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).step y h h0
  · exact tendsto_nhds_unique (lim _ y) (by simp only [FamNodeData.mul _ y hS hT]; exact (lim _ y).add (lim _ y))
  · exact tendsto_nhds_unique (lim _ y) (by simp only [FamNodeData.push _ h y h0]; exact lim _ _)
  · exact tendsto_nhds_unique (lim _ y) (by simp only [FamNodeData.rulesCondition _ T y h]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (ex (lim _ y)) ((ex (lim _ y)).add (ex (lim _ y)))
      fun i => (Ψ i).add y hS hT h

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
