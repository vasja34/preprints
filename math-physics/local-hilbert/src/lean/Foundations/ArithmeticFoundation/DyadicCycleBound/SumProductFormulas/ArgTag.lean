-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.ArgComp
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.ExistsLift

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable [Val]
def SubmoduleTagCondition : Prop := ∀ (ι : Type) (s : ℕ) (Φ : (ι → F) → SubmoduleAddMonoidAlgebraFrame) (b : (ι → F) → F), CompCondition b → HasSubmoduleBound s Φ →
  HasSubmoduleBound (10 * s) fun x => if b x = 1 then Φ x else 1
def TagCardCondition : Prop := ∀ (ι J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] (σ : ℕ)
  (tag : (ι → F) → J → submoduleSubmonoidEnd → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, CompCondition (tag · j k)) → (∀ j k, CompCondition (val · j k)) →
  HasSubmoduleBound (1000 * card J * (card submoduleSubmonoidEnd + card Kv + 1) * (σ + 1) ^ 2) fun x =>
    adjoinEqTop (∀ j j', tag x j = tag x j' → val x j = val x j')
def TagCardConditionArgTag : Prop := ∀ (ι J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] (σ T : ℕ) (ad : Fin T → ι)
  (tag : (ι → F) → J → submoduleSubmonoidEnd → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, CompCondition (tag · j k)) → (∀ j k, CompCondition (val · j k)) → ∃ Θ : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame,
  SubalgebraVal (1000 * card J * (card submoduleSubmonoidEnd + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = adjoinEqTop (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def HeightOneSpectrumAsIdealCondition : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, CompCondition (act · j)) → (∀ j k, CompCondition (val · j k)) → (∀ j k, CompCondition (out · j k)) →
  HasSubmoduleBound (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    adjoinEqTop (∀ i : Fin n, out x i = submoduleGtAct (act x · = 1) (val x) i)
def CardSubmoduleConditionArgTag : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (BinaryVector T → D ⊕ P → F) → SubmoduleAddMonoidAlgebraFrame),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧ SubalgebraVal (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (BinaryVector T × P → F) → SubmoduleAddMonoidAlgebraFrame, SubmoduleValCondition (s * 2 ^ T) Φ → ∃ d : BinaryVector T → D → F,
      ∀ x : BinaryVector T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure MonoSubmoduleLocArgData : Prop where
  mono : ∀ {T ι s s'} {Θ : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame}, SubalgebraVal s Θ → s ≤ s' → SubalgebraVal s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → SubmoduleAddMonoidAlgebraFrame}, HasSubmoduleBound s Φ → SubalgebraVal s fun x : BinaryVector T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ carrierInProof : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame}, SubalgebraVal s Θ → SubalgebraVal s' carrierInProof → SubalgebraVal (s + s') fun x => Θ x * carrierInProof x
  add : ∀ {T ι s s'} {Θ carrierInProof : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame}, SubalgebraVal s Θ → SubalgebraVal s' carrierInProof →
    SubalgebraVal (10 * (s + s') + T + 1) fun x => Θ x + carrierInProof x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (BinaryVector T → ι ⊕ B → F) → SubmoduleAddMonoidAlgebraFrame}, SubalgebraVal s Θ →
    SubalgebraVal (card B + s) fun x => ∑ b : BinaryVector T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} {f : (κ → F) → ι → F}, SubalgebraVal s Θ → (∀ i, CompCondition (f · i)) →
    SubalgebraVal s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame}, SubalgebraVal s Θ →
    HasSubmoduleBound (2 ^ T * s) fun x : BinaryVector T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma one_gt : HasSubmoduleBound s fun _ : ι → F => 1 :=
  (HasSubmoduleBound.prod_mem_card (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 0) nofun).mono (by simp) fun _ => by simp

lemma submodule_identity_arg_tag (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F) (f : (Fin n → F) → SubmoduleAddMonoidAlgebraFrame),
    (∀ y, SignTypeExactsCondition (f y)) → (∀ i, CompCondition (a · i)) → CompCondition o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ HasSubmoduleBound s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf _ ho
    exact ⟨1, by simp, submodule_in_proof_const (HasSubmoduleBound.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => (hf 0).computable_gt_is_saturated .ack_membership) fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    have v : ∀ t, CompCondition fun x : ι ⊕ F → F => x (.inr t) := fun t => CompCondition.exists_arithmetic_abelian_heights _
    have k := fun c : F => ih (fun x i => a (fun j => x (.inl j)) i.succ) _
      (fun y => f (Fin.cons c y)) (fun _ => hf _) (fun i => (ha _).support_eq_algebra_map Sum.inl) (v c)
    obtain ⟨s0, h0, mvPolynomialInProof⟩ := k 0
    obtain ⟨s1, h1, k1Impl⟩ := k 1
    refine ⟨_, ?_, submodule_in_proof_const (submodule_card ((submodule_gt fun c => submodule_gt_arg_comp ((ha 0).support_eq_algebra_map Sum.inl) (ho.support_eq_algebra_map Sum.inl) (v c)
      fun p q r => r = if p = c then q else 0).mul (mvPolynomialInProof.mul k1Impl))) fun x => ?_⟩
    · simp; omega
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff]
      rw [show f (a x) = f (Fin.cons (a x 0) fun i => a x i.succ) from congrArg f (Fin.cons_self_tail _).symm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (a x 0) with c | c <;> simp [c]
theorem submodule_card_arg_tag (ι : Type) [Fintype ι] (Φ : (ι → F) → SubmoduleAddMonoidAlgebraFrame) (hΦ : ∀ x, SignTypeExactsCondition (Φ x) := by submoduleArgComp) :
    HasSubmoduleBound (8 * 2 ^ card ι) Φ := by
  obtain ⟨s, h, k⟩ := submodule_identity_arg_tag (card ι) (ι := ι ⊕ Unit) (fun x i => x (.inl ((Fintype.equivFin ι).symm i)))
    (fun x => x (.inr ())) (fun y => Φ fun i => y (Fintype.equivFin ι i)) (fun _ => hΦ _) (fun _ => CompCondition.exists_arithmetic_abelian_heights _)
    (CompCondition.exists_arithmetic_abelian_heights _)
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_card ((submodule_gt_arg_comp (CompCondition.exists_arithmetic_abelian_heights (.inr ())) (CompCondition.exists_arithmetic_abelian_heights (.inr ())) (CompCondition.exists_arithmetic_abelian_heights (.inr ()))
    fun u _ _ => u = 1).mul k)) (by simp; omega)) fun x => ?_
  simpa [funext_iff, Unique.forall_iff] using (sum_identity_bool (1 : Unit → F) fun b => if b () = 1 then Φ x else 1).symm
private lemma submodule_gt_rel_arg_tag (arg : NumberFieldFinrankConditionVal → ι) (rel : MatrixOverCondition) : HasSubmoduleBound 1 fun x => rel.ev fun t => x (arg t) :=
  rel_gt_elim.2 ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => .inl (arg t), fun _ => rel, by simp, by simp,
    fun x => by simp⟩
private lemma submodule_eq_rel_arg_tag {b : (ι → F) → F} (hb : CompCondition b) (arg : Fin 3 → ι) (rel : (Fin 3 → F) → SignType) :
    HasSubmoduleBound 8 fun x => if b x = 1 then (rel fun t => x (arg t) : SignType) else 1 := by
  have v : ∀ t, CompCondition fun x : ι ⊕ F → F => x (.inr t) := fun t => CompCondition.exists_arithmetic_abelian_heights _
  have w : ∀ t, CompCondition fun x : ι ⊕ F → F => x (.inl (arg t)) := fun t => CompCondition.exists_arithmetic_abelian_heights _
  have k := fun c => HasSubmoduleBound.val (v c) (w 1) (w 2) fun y p q => if y = 1 then (rel ![c, p, q] : SignType) else 1
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_card ((submodule_gt fun c => submodule_gt_arg_comp (w 0) (hb.support_eq_algebra_map Sum.inl) (v c)
    fun p q r => r = if p = c then q else 0).mul ((k 0).mul (k 1)))) (by simp)) fun x => ?_
  have e : (fun t => x (arg t)) = ![x (arg 0), x (arg 1), x (arg 2)] := by
    ext t; fin_cases t <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, e]
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (x (arg 0)) with c | c <;> simp [c]
lemma submodule_eq_rel {b : (ι → F) → F} (hb : CompCondition b) (arg : NumberFieldFinrankConditionVal → ι) (rel : MatrixOverCondition) :
    HasSubmoduleBound 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with rel | ⟨t, gate, lit⟩
  · exact submodule_eq_rel_arg_tag hb (fun t => arg (.inl t)) rel
  have v : CompCondition fun x : ι ⊕ Unit → F => x (.inr ()) := CompCondition.exists_arithmetic_abelian_heights _
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_card ((submodule_gt_arg_comp (hb.support_eq_algebra_map Sum.inl) (CompCondition.exists_arithmetic_abelian_heights (.inl (arg (.inl 0)))) v
    fun p q r => r = if p = 1 then gate q else 0).mul
    (submodule_gt_rel_arg_tag (Sum.elim (fun _ => .inr ()) fun k => .inl (arg (.inr k))) (.inr (t, id, lit))))) (by simp)) fun x => ?_
  have e : ∀ (c : F) (G : F → SubmoduleAddMonoidAlgebraFrame), ∑ u : Unit → F, adjoinEqTop (u () = c) * G (u ()) = G c := fun c G => by
    simpa [funext_iff, Unique.forall_iff] using sum_identity_bool (fun _ : Unit => c) fun u => G (u ())
  refine Eq.trans ?_ (e (if b x = 1 then gate (x (arg (.inl 0))) else 0) fun u =>
    if u = 1 then mono (Val.var t) (Val.φ t fun k => lit k (x (arg (.inr k)))) else 1).symm
  by_cases h : b x = 1 <;> simp [h, MatrixOverCondition.ev]
theorem arg_rel : SubmoduleTagCondition := fun ι s Φ b hb h => by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := rel_gt_elim.1 h
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_card ((submodule_gt_prod fun c => submodule_eq_rel (hb.support_eq_algebra_map Sum.inl) (arg c) (rel c)).mul
    (submodule_gt fun a : A => submodule_gt_arg_comp (hb.support_eq_algebra_map Sum.inl) (CompCondition.exists_arithmetic_abelian_heights (.inr a)) (CompCondition.exists_arithmetic_abelian_heights (.inr a))
      fun c p _ => c ≠ 1 → p = 0))) (by omega)) fun x => ?_
  by_cases hx : b x = 1
  · simp [hx, h3]
  · simpa [hx, funext_iff] using (sum_identity_bool (K := SubmoduleAddMonoidAlgebraFrame) (0 : A → F) fun _ => 1).symm

lemma elim_gt_sum_product_formulas {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
    fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
    fun a => by congr 1; ext x (l | l) <;> rfl

variable {Θ carrierInProof : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame}
lemma submodule_arg (h : SubalgebraVal s Θ) (hs : s ≤ s') (e : ∀ x, carrierInProof x = Θ x) : SubalgebraVal s' carrierInProof := by
  obtain ⟨A, C, a, c, d, f, g, i, j⟩ := h
  exact ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => (e x).trans (j x)⟩
lemma prod_gt_arg_tag {Ψ : (BinaryVector T × ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : HasSubmoduleBound s Ψ) :
    SubalgebraVal s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := rel_gt_elim.1 h
  refine ⟨A, C, _, _, fun c t => (arg c t).elim (fun p => (p.1, .inl p.2)) fun a => (0, .inr a), rel,
    h1, h2, fun x => ?_⟩
  simp only [h3, ← sum_identity_cond_false]
  congr! with u _ g _ c _ t
  cases arg c t <;> simp
lemma elim_gt_arg_tag {B : Type} [Fintype B] {Θ : (BinaryVector T → ι ⊕ B → F) → SubmoduleAddMonoidAlgebraFrame} (h : SubalgebraVal s Θ) :
    SubalgebraVal (card B + s) fun x => ∑ b : BinaryVector T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1, Equiv.sumAssoc _ _ _ (arg c t).2), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, elim_gt_sum_product_formulas]
  congr! with b _ u _ g _ c _ t
  rcases (arg c t).2 with (_ | _) | _ <;> rfl
lemma matrix_identity_arg_tag (h : SubalgebraVal s Θ) (h' : SubalgebraVal s' carrierInProof) : SubalgebraVal (s + s') fun x => Θ x * carrierInProof x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', uniformBoundsArgComp, k1Impl, k2Impl, k3⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance, Sum.elim
    (fun c t => ((arg c t).1, (arg c t).2.map id .inl)) fun c t => ((arg' c t).1, (arg' c t).2.map id .inr),
    Sum.elim rel uniformBoundsArgComp, by simp; omega, by simp; omega, fun x => ?_⟩
  simp only [h3, k3, elim_gt_sum_product_formulas, sum_mul_sum, Fintype.prod_sum_type, prod_mul_distrib, Sum.elim_inl,
    Sum.elim_inr]
  congr! with b _ u _ g _ c _ t g _ c _ t
  · cases (arg c t).2 <;> rfl
  · cases (arg' c t).2 <;> rfl
lemma arg_rel_gt {f : (κ → F) → ι → F} (h : SubalgebraVal s Θ) (hf : ∀ i, CompCondition (f · i)) :
    SubalgebraVal s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map r id),
    fun c => (rel c).intermediateFieldGt fun t => Sum.elim φ (fun _ => id) (arg c t).2, h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [MatrixOverCondition.eval_identity_exists_lift]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  cases (arg c t).2
  exacts [e _ _, rfl]
lemma submodule_in_proof_arg_tag (h : SubalgebraVal s Θ) : HasSubmoduleBound (2 ^ T * s) fun x : BinaryVector T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine rel_gt_elim.2 ⟨BinaryVector T × A, BinaryVector T × C, inferInstance, inferInstance, fun c t =>
    (arg c.2 t).2.map (c.1 + (arg c.2 t).1, ·) (c.1 + (arg c.2 t).1, ·), fun c => rel c.2,
    by simpa using h1, by simpa using h2, fun x => ?_⟩
  rw [h3, ← (Equiv.curry _ _ F).sum_comp]
  simp only [Fintype.prod_prod_type]
  congr! with u _ g _ c _ t
  cases (arg c t).2 <;> rfl
lemma exists_submodule_arg_tag (h : SubalgebraVal s Θ) (b : ι) (v : F) : ∃ carrierInProof : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame, SubalgebraVal (10 * s) carrierInProof ∧
    ∀ x c, (∀ g, x g b = c) → carrierInProof x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hb : CompCondition fun x : BinaryVector T × (ι ⊕ A) → F => adjoinEqTop (x (0, .inl b) = v) :=
    (CompCondition.exists_arithmetic_abelian_heights _).map fun c => adjoinEqTop (c = v)
  refine ⟨_, submodule_arg (elim_gt_arg_tag (prod_gt_arg_tag ((submodule_gt_prod fun c => submodule_eq_rel hb (arg c) (rel c)).mul
    (submodule_gt fun a : A => submodule_gt_arg_comp hb (CompCondition.exists_arithmetic_abelian_heights (0, .inr a)) hb fun c p _ => c ≠ 1 → p = 0))))
    (by omega) fun _ => rfl, fun x c hc => ?_⟩
  by_cases hx : c = v
  · simp [hx, h3, hc]
  · simpa [hx, hc, funext_iff, prod_identity] using (sum_identity_bool (K := SubmoduleAddMonoidAlgebraFrame) (0 : BinaryVector T → A → F) fun _ => 1)
lemma c_ne_algebra_map_arg_tag {b : BinaryVector T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with c | c <;> simp [c, h]
  simpa [univ_sum_single] using this univ
lemma add_gt_arg_tag (h : SubalgebraVal s Θ) (h' : SubalgebraVal s' carrierInProof) : SubalgebraVal (10 * (s + s') + T + 1) fun x => Θ x + carrierInProof x := by
  obtain ⟨A, a1, a2⟩ := exists_submodule_arg_tag (arg_rel_gt (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h
    fun _ => CompCondition.exists_arithmetic_abelian_heights _) (.inr ()) 0
  obtain ⟨B, b1_impl, b2_impl⟩ := exists_submodule_arg_tag (arg_rel_gt (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h'
    fun _ => CompCondition.exists_arithmetic_abelian_heights _) (.inr ()) 1
  refine submodule_arg (elim_gt_arg_tag (matrix_identity_arg_tag (prod_gt_arg_tag (submodule_gt fun i : Fin T => submodule_gt_arg_comp (CompCondition.exists_arithmetic_abelian_heights (Pi.single i 1, .inr ()))
    (CompCondition.exists_arithmetic_abelian_heights (0, .inr ())) (CompCondition.exists_arithmetic_abelian_heights (0, .inr ())) fun p q _ => p = q)) (matrix_identity_arg_tag a1 b1_impl))) (by simp; omega)
    fun x => ?_
  rw [← Fintype.sum_of_injective (fun (c : F) _ _ => c) (fun a b h => congrFun₂ h 0 ())
    (fun c => (if c = 0 then Θ x else 1) * if c = 1 then carrierInProof x else 1) _ (fun u hu => ?_) fun c => ?_]
  · rw [show (univ : Finset F) = {0, 1} from rfl]; simp
  · by_contra hNeInProof
    rw [prod_identity] at hNeInProof
    have := prod_identity_indep (left_ne_zero_of_mul hNeInProof)
    exact hu ⟨u 0 (), funext₂ fun g _ => (c_ne_algebra_map_arg_tag (b := (u · ())) (by simpa using this) g).symm⟩
  · rw [a2 _ c fun _ => rfl, b2_impl _ c fun _ => rfl]; simp

theorem submodule_arg_prod_gt : MonoSubmoduleLocArgData := ⟨fun h hs => submodule_arg h hs fun _ => rfl,
  fun h => submodule_arg (prod_gt_arg_tag (submodule_gt_ring h (0, ·))) le_rfl fun _ => by simp, matrix_identity_arg_tag, add_gt_arg_tag, elim_gt_arg_tag, arg_rel_gt, submodule_in_proof_arg_tag⟩
lemma SubalgebraVal.lift' {V V' : Val} (h : V.Le V') {Θ : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} (H : @SubalgebraVal V _ _ s Θ) :
    @SubalgebraVal V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose uniformBoundsArgComp r e using fun c => MatrixOverCondition.exists_lift_impl h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), uniformBoundsArgComp, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ => (e c _).symm
lemma SubalgebraVal.lift (H : @SubalgebraVal Val.aevalEqZeroSValid _ _ s Θ) : SubalgebraVal s Θ := SubalgebraVal.lift' (Val.val_in_proof_exists_lift _) H
end
end ArithmeticProofFramework.DyadicCycleBound
