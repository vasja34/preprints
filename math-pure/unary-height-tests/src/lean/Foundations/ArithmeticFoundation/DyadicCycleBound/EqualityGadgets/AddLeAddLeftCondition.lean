-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.UniformBounds

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)


noncomputable section

namespace UnusedVariablesUnusedSectionVarsTheory

section pow_le_pow_iff_right_one_lt_two
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : RealDepData (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : ZeroRelativeInequalityAtSubmodule}

lemma mono_condition_gt_sum {ν : (R → F) → N} (h : MonoCondition Γ c ν) (r : ι → R) (f : ι → N → F → ℕ) (hι : SubringIsomorphic z c' ι)
    (hf : ∀ j n t, f j n t ≤ L) : MonoCondition Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) :=
  (h.sum' (fun j => some (r j)) f (hι.mono (Nat.le_add_right _ L)) le_rfl
    (fun n b => (sum_le_card_nsmul _ _ _ fun j _ => hf j n _).trans (cast_matrix_inst_fintype_priority hι (a_le_pow_inst_fintype_priority L)))
    (pow_bound_in_proof_inst_fintype_priority (c := 0) zero_le)).mono ((cast_matrix_inst_fintype_priority (a_le_pow_inst_fintype_priority 2) le_rfl).trans (pow_bound_in_proof_inst_fintype_priority (by omega))) le_rfl

lemma subring_card_add_le_add_left_condition : SubringIsomorphic z (card H + 4) (UniformBoundsImpl z H) :=
  (SubringIsomorphic.inl_mem_inr (SubringIsomorphic.inl_mem_inr SubringIsomorphic.fin (SubringIsomorphic.coeff_eq_support H)) (SubringIsomorphic.coeff_eq_support (Bool ⊕ Unit))).mono (by simp; omega)

lemma elim_card_le_add (h β ld : ℕ) (s : ThreeSymbols) : elimCardOrderReductionHypotheses h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [elimCardOrderReductionHypotheses]

variable {r : (R → F) → ℕ} (hr : MonoCondition Γ c r) (prodEvalIdentity : UniformBoundsImpl z H → R)
include hr

lemma mono_condition_gt_sum_add_le_add_left_condition : MonoCondition Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, cardInl β ld (r ω) (fun i => ω (prodEvalIdentity i)) i :=
  mono_condition_gt_sum hr prodEvalIdentity (fun i n t => if i.1.1 < n ∧ t = 1 then elimCardOrderReductionHypotheses (card H) β ld (elimEncodeBound i.2) else 0) subring_card_add_le_add_left_condition
    fun i n t => by split_ifs; exacts [elim_card_le_add .., zero_le]

lemma mono_condition_gt_add_le_add_left_condition (i : UniformBoundsImpl z H) : MonoCondition Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => existsMvPolynomialAeval (cardInl β ld (r ω) fun i => ω (prodEvalIdentity i)) i :=
  mono_condition_gt_sum hr prodEvalIdentity (fun i' n t => if Fintype.equivFin _ i' < Fintype.equivFin _ i then
    (if i'.1.1 < n ∧ t = 1 then elimCardOrderReductionHypotheses (card H) β ld (elimEncodeBound i'.2) else 0) else 0) subring_card_add_le_add_left_condition
    fun i n t => by split_ifs; exacts [elim_card_le_add .., zero_le, zero_le]

lemma mono_condition_gt_option (i : Option (Fin z × H)) : MonoCondition Γ (2 * c + 2 * card H + 2000) fun ω => SupportLeLog (r ω) (fun i => ω (prodEvalIdentity i)) i := by
  rcases i with _ | j
  · have h := (hr.log_le_finrank prodEvalIdentity (fun i n t => ¬ i.1.1 < n ∧ t = 1) subring_card_add_le_add_left_condition).map (· ≠ 0)
    exact (h.mono (by omega)).congr fun ω => by simp [SupportLeLog]
  · exact ((hr.eval_eq_zero (MonoCondition.product_submodules fun t => MonoCondition.sub_is_saturated (prodEvalIdentity (j, t)))).map fun s => j.1 < s.1 ∧ ¬ EncodeBoundActCondition s.2).mono
      (by simp; omega)

lemma mono_condition_gt_equality_gadgets (fl : G → Equiv.Perm H) (A : H → LogHeightCondition 𝓦.W H G β ld) (isUnitComap : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : UniformBoundsImpl z H ⊕ Option (Fin z × H)) : MonoCondition Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => submoduleIsUnitComap fl A isUnitComap (r ω) (fun i => ω (prodEvalIdentity i)) v i := by
  rcases i with i | i
  · exact (((hr.eval_eq_zero (MonoCondition.sub_is_saturated (prodEvalIdentity i))).eval_eq_zero (mono_condition_gt_add_le_add_left_condition (β := β) (ld := ld) hr prodEvalIdentity i)).map fun s =>
      submoduleGuard (z := z) (card_gt_cond_nonempty_of_card_le fl) (fun v w => A i.1.2 (elimEncodeBound i.2) v fun l => w (l.map (isUnitComap v i.1) id))
        (i.1.1 < s.1.1 ∧ s.1.2 = 1) s.2 v).mono (by omega)
  · exact ((mono_condition_gt_option hr prodEvalIdentity i).map fun (s : Prop) (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (adjoinEqTop (¬ s) : SubmoduleAddMonoidAlgebraFrame)).mono (by omega)
end pow_le_pow_iff_right_one_lt_two

section onePointInfinite
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {lab : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev elimLab (lab : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim lab fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma valuation_condition_gt_inl_add_le_add_left_condition {ω} (h : ValuationCondition σ (elimLab lab U i) ω) : ValuationCondition σ lab fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)

lemma inr_bound_add_le_add_left_condition {ω} (h : ValuationCondition σ (elimLab lab U i) ω) (c : Bool) : subgroupEquivEval (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, c))

lemma uniform_bounds_le_mul {ω} (h : ValuationCondition σ (elimLab lab (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, inlUniformBounds (r o) (fun i : UniformBoundsImpl z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  have k : ∀ o, inlUniformBounds (r o) (fun i : UniformBoundsImpl z H => ω (.inr ((o, i.1), i.2))) ≤
      ∑ c : Bool, subgroupEquivEval fun j : Fin z × H => ω (.inr ((o, j), .inl c)) = 1 := fun o =>
    (cand_le fun _ h => h.2).trans_eq (by simp only [sum_identity_cond_nonempty_of_card_le]; exact Fintype.sum_prod_type_right _)
  refine (sum_le_sum fun o _ => k o).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ σ fun c _ => ?_).trans_eq (by simp)
  exact (sum_identity_relative_inequality_at fun u : X' × Fin z × H => ω (.inr (u, .inl c)) = 1).ge.trans (inr_bound_add_le_add_left_condition h c)

lemma uniform_bounds_le_card {β ld : ℕ} {ω} (h : ValuationCondition σ (elimLab lab (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, cardInl β ld (r o) (fun i : UniformBoundsImpl z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  have k := uniform_bounds_le_mul h r
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 4 * card H * (2 * β * card H) ^ 2 * z *
        inlUniformBounds (r o) fun i : UniformBoundsImpl z H => ω (.inr ((o, i.1), i.2))) := sum_le_sum fun o _ => by
        refine ((Nat.pow_le_pow_left (card_inl_le_card _) 2).trans add_sq_le).trans ?_
        have := (inl_le_card (r := r o) fun i : UniformBoundsImpl z H => ω (.inr ((o, i.1), i.2))).trans
          (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (hr o)))
        generalize inlUniformBounds (r o) (fun i : UniformBoundsImpl z H => ω (.inr ((o, i.1), i.2))) = f at this ⊢
        rw [mul_add, mul_pow _ f]
        have := Nat.mul_le_mul_left (2 * (2 * β * card H) ^ 2 * f) this
        nlinarith
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ k).trans_eq (by ring)) _
end onePointInfinite

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]

def AddLeAddLeftCondition {W Λ : Type} {z β : ℕ} (isUnitComap : H → Fin z × H → Bool × Fin β → Λ) (r : ℕ) (x : H → Λ → W) : Prop :=
  ∀ u : Fin z × H, u.1 < r → ∀ v t, x v (isUnitComap v u (true, t)) = x (v + u.2) (isUnitComap (v + u.2) u (false, t))

theorem sum_bound_add_le_add_left_condition (fl : G → Equiv.Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : SubmoduleFinAttributeCandData) (X X' R Λ : Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) (lab : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.submoduleSlotsIdle → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (r : X' → (R → F) → ℕ)
    (isUnitComap : H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N' : ℕ), 𝒜.SubringLamCondition → 𝒜.k < 𝒜.km →
    RelativeInequalityAtEquivCondition 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → DepSubmoduleSubgroupEquivDepData 𝒜.P 𝒜.k 𝒜.f lab V → (∀ o, MonoCondition 𝒜.Γ c (r o)) →
    (∀ o κ, c' * r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X * 𝒜.Γ.logHeightLeFinrankPreLam c' ≤ 𝒜.nb →
    (∀ κ, ValuationCondition 𝒜.σ₁ lab κ → ∑ o, (r o κ + 1) ≤ N') →
    MvPolynomialMvPolynomialIdentity 𝒜 c N (ValuationCondition 𝒜.σ₁ lab) V (fun κ a => adjoinEqTop (q κ a ∧ ∀ o, AddLeAddLeftCondition isUnitComap (r o κ) fun v => a (ε (o, v)))) →
    ∃ (R' Λ' : Type) (_ : Fintype R') (_ : Fintype Λ') (lab' : R' → Option (ℕ × Bool))
      (V' : (R' → F) → (𝒜.submoduleSlotsIdle → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame) (ι : R → R') (μ : Λ → Λ') (M : X' → (R' → F) → ℕ)
      (cm : H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R + 3 * card X * 𝒜.z ∧ DepSubmoduleSubgroupEquivDepData 𝒜.P (𝒜.k + 1) 𝒜.f lab' V' ∧
      (∀ ω, ValuationCondition 𝒜.σ₁ lab' ω → ValuationCondition 𝒜.σ₁ lab fun i => ω (ι i)) ∧ (∀ o, MonoCondition 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c' * r o fun i => ω (ι i)) ∧
      (∀ ω, ValuationCondition 𝒜.σ₁ lab' ω → ∑ o, M o ω ^ 2 ≤
        2 * ∑ o, ((r o fun i => ω (ι i)) * card H * (ld + 1)) ^ 2 + c' * (𝒜.z * 𝒜.σ₁)) ∧
      MvPolynomialMvPolynomialIdentity (𝒜.next 1) c' (N + c' * N') (ValuationCondition 𝒜.σ₁ lab') V' fun ω (a : X → Λ' → 𝒜.W) =>
        adjoinEqTop (q (fun i => ω (ι i)) (fun x l => a x (μ l)) ∧
          ∀ o, SubmoduleCompletion (condInProof fl) (fun _ => M o ω) fun v s => a (ε (o, v)) (cm v s)) := by
  obtain ⟨L, hL⟩ : ∃ L, L = card H * (ld + 1 + 4 * β * card H) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = card H * (card H * card G * L + 4 * card H + 1) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ +
    8 * card H * (2 * β * card H) ^ 2 := ⟨_, rfl⟩
  refine ⟨c', by omega, fun 𝒜 X X' R Λ _ _ _ _ ε lab V q r isUnitComap N N' ok hk hH hR hr hz h1 h2 hN h => ?_⟩
  choose A hA hA' using hH
  have hX : card X = card X' * card H := by rw [← Fintype.card_congr ε, Fintype.card_prod]
  have hU : card (X' × Fin 𝒜.z × H) = card X * 𝒜.z := by simp [hX]; ring
  have hz1Impl : 𝒜.z ≤ 𝒜.Γ.logHeightLeFinrankPreLam c' := ((pow_one _).ge.trans pow_bound_in_proof_is_saturated).trans (pow_bound_le (by omega))
  obtain ⟨V', hR', s1⟩ := MvPolynomialMvPolynomialIdentity.polynomial_identity_planar_tensor_families (U := X' × Fin 𝒜.z × H) (B := Unit) ok hk hR q
    (fun κ a u => u.2.1 < r u.1 κ → ∀ v t, a (ε (u.1, v)) (isUnitComap v u.2 (true, t)) =
      a (ε (u.1, v + u.2.2)) (isUnitComap (v + u.2.2) u.2 (false, t)))
    (fun κ a u s => if u.2.1 < r u.1 κ then
      submoduleUniformBounds (𝓦 := (𝒜.next 1).relativeInequalityAtEqualityGadgets) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (isUnitComap v u.2 t)) s else adjoinEqTop (s = none))
    (fun κ a u => encodeBoundMaskedFourVertexModel (u.2.1 < r u.1 κ)
      (submoduleUniformBounds (𝓦 := (𝒜.next 1).relativeInequalityAtEqualityGadgets) fl (A u.2.2) fun v t => a (ε (u.1, v)) (isUnitComap v u.2 t)))
    (fun κ a u => by
      by_cases hu : u.2.1 < r u.1 κ
      · simp only [hu, ite_true, forall_const]
        exact ok.1 ▸ hA u.2.2 fun v t => a (ε (u.1, v)) (isUnitComap v u.2 t)
      · simpa only [hu, ite_false, false_imp_iff] using ConstVarSaturationData.sum_small_gt 𝒜.p)
    (fun κ a u s => by convert inl_eq_encode_bound _ _ s) (fun κ a u b => encode_bound_eq_zero _ _) h1
    ((Nat.mul_le_mul_left _ (pow_bound_le (by omega))).trans h2) (hU ▸ (Nat.mul_le_mul_left _ hz1Impl).trans h2)
    (h.congr fun κ a => by simp only [prod_identity, mul_identity_tactic_sign_type, AddLeAddLeftCondition, Prod.forall])
  let prodEvalIdentity : X' → UniformBoundsImpl 𝒜.z H → R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) := fun o i => .inr ((o, i.1), i.2)
  let M : X' → (R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F) → ℕ := fun o ω =>
    ∑ i, cardInl β ld (r o fun i => ω (.inl i)) (fun i => ω (prodEvalIdentity o i)) i
  have hM : ∀ o ω, M o ω ≤ c' * r o fun i => ω (.inl i) := fun o ω =>
    (card_inl_le_card_uniform_bounds _).trans (Nat.mul_le_mul_right _ (by omega))
  have hMonoConditionEqInl : ∀ o, MonoCondition 𝒜.Γ c₁ (M o) := fun o => (mono_condition_gt_sum_add_le_add_left_condition ((hr o).comp Sum.inl) (prodEvalIdentity o)).mono (by omega)
  have s2 := MvPolynomialMvPolynomialIdentity.op_mv_polynomial (𝒜 := 𝒜.next 1) (Q := Unit) (en := condInProof fl) (c₂ := 2 * card H + card (H × G) + 10)
    (U := (H × G) × Fin 𝒜.z) (C' := UniformBoundsImpl 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (N' := n₁ * N')
    (SubmoduleParSubalgebraMatrixBindData := fun ω a => adjoinEqTop (q (fun i => ω (.inl i)) a)) ((SubringIsomorphic.inl_mem_inr (SubringIsomorphic.coeff_eq_support _) SubringIsomorphic.fin).mono (by omega))
    ((SubringIsomorphic.mpr_in_proof subring_card_add_le_add_left_condition (show SubringIsomorphic 𝒜.z (1 + card H + 0 + 1) (Option (Fin 𝒜.z × H)) by
      rw [SubringIsomorphic, Fintype.card_option]
      exact add_le_pow_inst_fintype_priority (c := 1 + card H) (c' := 0) (SubringIsomorphic.inl_mem_inr SubringIsomorphic.fin (SubringIsomorphic.coeff_eq_support H)) (pow_zero _).ge)).mono (by omega))
    (fun _ v o => ε (o, v)) (fun _ _ _ _ h => congrArg Prod.fst (ε.injective h)) id
    (fun _ o v s => (hMonoConditionEqInl o).map fun m => (∃ c, condInProof fl s.1 c = v) ∧ s.2 < m)
    (fun _ o v i => hc₁ ▸ mono_condition_gt_equality_gadgets (𝓦 := (𝒜.next 1).relativeInequalityAtEqualityGadgets) ((hr o).comp Sum.inl) (prodEvalIdentity o) fl A isUnitComap v i)
    (fun _ o ω => card_inl_gt (𝓦 := (𝒜.next 1).relativeInequalityAtEqualityGadgets) fl A hA' isUnitComap (fun i => ω (prodEvalIdentity o i)) ((hM o ω).trans (hz ..)))
    (fun ω hω => by
      rw [Fintype.sum_unique, ← hL, ← hn₁, ← mul_sum]
      exact Nat.mul_le_mul_left _ (hN _ (valuation_condition_gt_inl_add_le_add_left_condition hω)))
    (s1.congr fun ω a => by simp only [Fintype.prod_unique, Fintype.prod_prod_type (α₁ := X')]; rfl)
  refine ⟨_, _, _, _, _, V', Sum.inl, Sum.inl, M, fun v s => .inr (((), v), s), ?_, hR', fun ω => valuation_condition_gt_inl_add_le_add_left_condition,
    fun o => (hMonoConditionEqInl o).mono (by omega), hM, fun ω hω => ?_,
    (s2.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)).congr fun ω a => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod _ (Bool ⊕ Unit), hU]; simp; ring_nf; rfl
  · exact (uniform_bounds_le_card hω _ fun o => (Nat.le_mul_of_pos_left _ (by omega)).trans (hz o _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · rw [Fintype.card_prod Unit, Fintype.card_unit]; omega
  · simp only [mul_identity_tactic_sign_type, Unique.forall_iff, id]; rfl

end UnusedVariablesUnusedSectionVarsTheory

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
