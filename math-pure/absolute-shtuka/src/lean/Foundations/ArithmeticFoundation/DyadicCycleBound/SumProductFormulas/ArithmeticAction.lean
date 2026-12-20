-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.ArgsOps

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)

set_option maxRecDepth 8000
noncomputable section

variable {l a n cardFactorial : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankConditionVal k ↪ Fin (a + 1)) (cd : 𝓜.intermediateFieldFinInf → Fin cardFactorial → F)

lemma one_identity_arithmetic_action {cd : 𝓜.intermediateFieldFinInf → Fin cardFactorial → F} (h0 : ∀ k, cd k ≠ 0) (sh : Fin (a + 1) × Fin l → F)
    (u : Fin (a + 1) → SubmoduleIdealMvPowerSeries l) : toExtArgsOps e cd 0 sh u = 1 :=
  prod_eq_one fun k _ => ite_eq_right (h0 k).symm

lemma elim_identity_arithmetic_action (Λ : Type) (f : (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) :
    ∃ (cardFactorialSumProductFormulas : Fin cardFactorial → F) (sh : Fin (a + 1) × Fin l → F) (analyticAtGtPolynomial : Fin (a + 1) → Option Λ),
      cd.Injective → 𝓜.RelativeInequalityAt Λ f → ∀ w, f w = toExtArgsOps e cd cardFactorialSumProductFormulas sh fun r => (analyticAtGtPolynomial r).elim 0 w := by
  by_cases h : 𝓜.RelativeInequalityAt Λ f
  swap
  · exact ⟨0, 0, fun _ => none, fun _ h' => absurd h' h⟩
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨cd k, fun p => Function.extend (e k) sh 0 p.1 p.2, Function.extend (e k) arg fun _ => none,
    fun hc _ w => ?_⟩
  rw [toExtArgsOps, Fintype.prod_eq_single k fun k' hk => ite_eq_right fun q => hk (hc q).symm, ite_eq_left rfl, h]
  simp only [(e k).injective.extend_apply]

def cardFactorialArithmeticAction {Λ : Type} (f : (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) : Fin cardFactorial → F := (elim_identity_arithmetic_action e cd Λ f).choose
def elimIdentityInjectiveArithmeticAction {Λ : Type} (f : (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) : Fin (a + 1) × Fin l → F := (elim_identity_arithmetic_action e cd Λ f).choose_spec.choose
def elimIdentityInjective {Λ : Type} (f : (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) : Fin (a + 1) → Option Λ :=
  (elim_identity_arithmetic_action e cd Λ f).choose_spec.choose_spec.choose
lemma card_factorial_identity_sum_product_formulas {Λ : Type} {f : (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame} (hc : cd.Injective) (h : 𝓜.RelativeInequalityAt Λ f) (w : Λ → SubmoduleIdealMvPowerSeries l) :
    f w = toExtArgsOps e cd (cardFactorialArithmeticAction e cd f) (elimIdentityInjectiveArithmeticAction e cd f) fun r => (elimIdentityInjective e cd f r).elim 0 w :=
  (elim_identity_arithmetic_action e cd Λ f).choose_spec.choose_spec.choose_spec hc h w

variable {Λ C T : Type} (st : Λ → Option (Option T)) (op : C → (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame)

def integrableOnGtNorm : C ⊕ Λ → Option T := Sum.elim (fun _ => none) fun i => (st i).join
def ArithmeticActionImpl (b : Bool) (j : C ⊕ Λ) : Prop := cond b (integrableOnGtNorm st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))
def subtypeEqA (j : C ⊕ Λ) (r : Fin (a + 1)) : Option Λ :=
  j.elim (fun c => if (elimIdentityInjective e cd (op c) r).map st = some none then none else elimIdentityInjective e cd (op c) r) some
def cardFactorialOption (cn : Option Λ ↪ (Fin n → F)) (j : C ⊕ Λ) : CoeffConstantZeroCondition cardFactorial l (a + 1) n → F :=
  Sum.elim (j.elim (fun c => cardFactorialArithmeticAction e cd (op c)) 0) (Sum.elim (j.elim (fun c => elimIdentityInjectiveArithmeticAction e cd (op c)) 0)
    fun p => cn (subtypeEqA e cd st op j p.1) p.2)

lemma elim_inl_arithmetic_action_ne {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : ArithmeticActionImpl st op b j) (r : Fin (a + 1)) :
    subtypeEqA e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [subtypeEqA, Sum.elim_inl]
    split_ifs with q
    · simp
    · intro d
      simp [d, hi] at q
  · rintro ⟨⟩
    cases b <;> simp [ArithmeticActionImpl, integrableOnGtNorm, hi] at hj

lemma card_factorial_identity_arithmetic_action {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.RelativeInequalityAt Λ (op c)) {w : Λ → SubmoduleIdealMvPowerSeries l}
    (hw : ∀ i, st i = none → w i = 0) :
    toExtArgsOps e cd (fun k => cardFactorialOption e cd st op cn (.inl c) (.inl k)) (fun k => cardFactorialOption e cd st op cn (.inl c) (.inr (.inl k)))
      (fun r => (subtypeEqA e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [card_factorial_identity_sum_product_formulas e cd hc h]
  refine congrArg (toExtArgsOps e cd _ _) (funext fun r => ?_)
  simp only [subtypeEqA, Sum.elim_inl]
  split_ifs with d
  · obtain ⟨i, hi, hs⟩ := Option.map_eq_some_iff.1 d
    rw [hi]
    exact (hw i hs).symm
  · rfl

variable {matrixSubmoduleZModCastSuccVal subArithmeticAction : Type} [Fintype matrixSubmoduleZModCastSuccVal] [Fintype subArithmeticAction] (siImpl : matrixSubmoduleZModCastSuccVal → Option (C ⊕ Λ)) (topIdentityArithmeticAction : subArithmeticAction → Option (C ⊕ Λ))

def elimBind : matrixSubmoduleZModCastSuccVal × Fin (a + 1) ⊕ subArithmeticAction → Option Λ :=
  Sum.elim (fun j => (siImpl j.1).bind (subtypeEqA e cd st op · j.2)) fun s => (topIdentityArithmeticAction s).bind (subtypeEqA e cd st op · 0)

lemma elim_bind_iff (hi : ∀ j, ArithmeticActionImpl st op false j ↔ ∃ s, siImpl s = some j) (ho : ∀ j, ArithmeticActionImpl st op true j ↔ ∃ s, topIdentityArithmeticAction s = some j)
    (i : Λ) : (∀ j, elimBind e cd st op siImpl topIdentityArithmeticAction j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun H => ?_⟩
  · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [elimBind, hs, subtypeEqA])
  · rintro (⟨s, r⟩ | s) H' <;> obtain ⟨j, hj, hn⟩ := Option.bind_eq_some_iff.1 H'
    · exact elim_inl_arithmetic_action_ne e cd st op H ((hi j).2 ⟨_, hj⟩) _ hn
    · exact elim_inl_arithmetic_action_ne e cd st op H ((ho j).2 ⟨_, hj⟩) _ hn

lemma elim_eq_prod_arithmetic_action [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.RelativeInequalityAt Λ (op c)) (hi : ∀ j, ArithmeticActionImpl st op false j ↔ ∃ s, siImpl s = some j)
    (hu : ∀ s s' j, siImpl s = some j → siImpl s' = some j → s = s') {w : Λ → SubmoduleIdealMvPowerSeries l} (hw : ∀ i, st i = none → w i = 0) :
    ∏ s, toExtArgsOps e cd (fun k => (siImpl s).elim 0 (cardFactorialOption e cd st op cn) (.inl k))
      (fun k => (siImpl s).elim 0 (cardFactorialOption e cd st op cn) (.inr (.inl k)))
      (fun r => (elimBind e cd st op siImpl topIdentityArithmeticAction (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  refine (prod_congr rfl fun s _ => ?_).trans ((elim_eq_prod_power_estimates siImpl (Sum.elim (op · w) 1) ?_).trans (by simp))
  · simp only [elimBind, Sum.elim_inl]
    rcases hs : siImpl s with _ | c | i
    · exact one_identity_arithmetic_action e h0 _ _
    · exact card_factorial_identity_arithmetic_action e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
    · exact one_identity_arithmetic_action e h0 _ _
  · rintro (c | i) hc
    · obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun d => hc (congrFun d w)
      exact ⟨s, hs, fun t ht => hu _ _ _ ht hs⟩
    · exact absurd rfl hc

lemma bind_identity_arithmetic_action (ho : ∀ j, ArithmeticActionImpl st op true j ↔ ∃ s, topIdentityArithmeticAction s = some j) (x : T → SubmoduleIdealMvPowerSeries l) (w : Λ → SubmoduleIdealMvPowerSeries l) :
    (∀ i, IsSaturatedImpl x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((topIdentityArithmeticAction s).bind (integrableOnGtNorm st)).elim 0 x = (elimBind e cd st op siImpl topIdentityArithmeticAction (.inr s)).elim 0 w := by
  refine ⟨fun H => ⟨fun i hi => by simpa [hi, IsSaturatedImpl] using H i, fun s => ?_⟩, fun H i => ?_⟩
  · rcases hs : topIdentityArithmeticAction s with _ | c | i
    · simp [elimBind, hs]
    · simpa [ArithmeticActionImpl, integrableOnGtNorm] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩
      have h2 := H i
      rcases d : st i with _ | _ | _ <;> simp_all [ArithmeticActionImpl, integrableOnGtNorm, IsSaturatedImpl, elimBind, subtypeEqA]
  · rcases d : st i with _ | _ | u
    · exact H.1 i d
    · trivial
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [ArithmeticActionImpl, integrableOnGtNorm, d])
      simpa [elimBind, hs, integrableOnGtNorm, d, subtypeEqA, IsSaturatedImpl, eq_comm] using H.2 s

lemma subring_eq_is_saturated [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hcnImpl : cn none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.RelativeInequalityAt Λ (op c))
    (hi : ∀ j, ArithmeticActionImpl st op false j ↔ ∃ s, siImpl s = some j) (ho : ∀ j, ArithmeticActionImpl st op true j ↔ ∃ s, topIdentityArithmeticAction s = some j)
    (hu : ∀ s s' j, siImpl s = some j → siImpl s' = some j → s = s') (x : T → SubmoduleIdealMvPowerSeries l) :
    subringArgsOps e cd (fun s => (siImpl s).elim 0 (cardFactorialOption e cd st op cn))
      (fun s k => (topIdentityArithmeticAction s).elim 0 (cardFactorialOption e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((topIdentityArithmeticAction s).bind (integrableOnGtNorm st)).elim 0 x) =
      ∑ w, adjoinEqTop (∀ i, IsSaturatedImpl x (st i) (w i)) * ∏ c, op c w := by
  have e1 : ∀ (o : Option (C ⊕ Λ)) r, (fun k => o.elim 0 (cardFactorialOption e cd st op cn) (.inr (.inr (r, k)))) =
      cn (o.bind (subtypeEqA e cd st op · r)) := by
    rintro (_ | _) _
    · exact hcnImpl.symm
    · rfl
  have e2 : Sum.elim (fun (j : matrixSubmoduleZModCastSuccVal × _) k => (siImpl j.1).elim 0 (cardFactorialOption e cd st op cn) (.inr (.inr (j.2, k))))
      (fun s k => (topIdentityArithmeticAction s).elim 0 (cardFactorialOption e cd st op cn) (.inr (.inr (0, k)))) =
      fun j => cn (elimBind e cd st op siImpl topIdentityArithmeticAction j) := by
    ext1 (_ | _) <;> exact e1 ..
  rw [subringArgsOps, e2]
  simp only [elim_identity_args_ops hcnImpl, elim_bind_iff e cd st op siImpl topIdentityArithmeticAction hi ho]
  simp only [bind_identity_arithmetic_action e cd st op siImpl topIdentityArithmeticAction ho, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine (sum_identity_power_estimates (fun w j => (elimBind e cd st op siImpl topIdentityArithmeticAction (.inl j)).elim 0 w)
    (fun w H => ⟨⟨w, H.1, fun _ => rfl, H.2⟩, elim_eq_prod_arithmetic_action e cd st op siImpl topIdentityArithmeticAction hc h0 h hi hu H.1⟩)
    (fun w w' H H' d => funext fun i => ?_) fun u ⟨w, h1, h2, h3⟩ => ?_).symm
  · by_cases hs : st i = none
    · rw [H.1 i hs, H'.1 i hs]
    · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
      simpa [elimBind, hs, subtypeEqA] using congrFun d (s, 0)
  · cases funext h2
    exact ⟨w, ⟨h1, h3⟩, rfl⟩

end
end ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
