-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.AddLeAddLeftCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)


noncomputable section

namespace UnusedVariablesUnusedSectionVarsTheory
variable {𝓦 : ZeroRelativeInequalityAtSubmodule} {V P Λ Λ' U U₀ : Type} [Fintype V] [Fintype P] [Fintype U] [Fintype U₀] {N z : ℕ}
  {en : P → Bool → V} {n : P → ℕ}

lemma elim_gt_card_condition {g : (V → Λ → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame} (h : SubsemiringMvPolynomial N en n g) (e : Λ → Λ') :
    SubsemiringMvPolynomial N en n fun x : V → Λ' → 𝓦.W => g fun v l => x v (e l) := by
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3, h4, h5⟩ := h
  have he : ∀ (x : Λ' → 𝓦.W) (θ : Θ → 𝓦.W), (fun j => Sum.elim x θ (Sum.map e id j)) = Sum.elim (fun l => x (e l)) θ :=
    fun x θ => by ext (j | j) <;> rfl
  exact ⟨Θ, C, _, _, k, h, fun c w => A c fun j => w (j.map e id), h1, h2, fun c => ZeroRelativeInequalityAtSubmodule.comp (h3 c) _,
    fun c x θ θ' H => by simp only [he]; exact h4 _ _ _ _ H, fun x => by simp only [he]; exact h5 _⟩

lemma elim_gt_equality_gadgets {W : Type} [Fintype W] (Φ : (V → U ⊕ U₀ → W) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ y, Φ y = ∑ y : V → U → W, ∑ y' : V → U₀ → W, Φ fun v => Sum.elim (y v) (y' v) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun y => (fun v u => y v (.inl u), fun v u => y v (.inr u)),
    fun p v => Sum.elim (p.1 v) (p.2 v), fun y => by ext v (u | u) <;> rfl, fun _ => rfl⟩ _ _
    fun y => congrArg Φ (by ext v (u | u) <;> rfl)

lemma exists_card_submodule_completion {g : (V → Λ ⊕ U₀ → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame} (h : SubsemiringMvPolynomial N en n g) (hn : ∀ p, n p ≤ z) (hN : N ≤ z) (e : U₀ ↪ U)
    (T : (V → U₀ → 𝓦.W) → Prop) {f : (V → Λ → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame}
    (hf : ∀ x, f x = ∑ y : V → U₀ → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) * adjoinEqTop (T y)) :
    ∃ lv, ∃ op : V → Fin z → _, RelativeInequalityAtFinrankCondition (U := U ⊕ (P × Fin z ⊕ Fin z)) (card V * (card U₀ + N)) f
      (fun w => SubmoduleCompletion en n (fun v s => w v (.inr (.inr (.inl s)))) ∧ T fun v u => w v (.inr (.inl (e u)))) lv op := by
  obtain ⟨lv, op, h1, h2, h3⟩ := (elim_gt_card_condition h (Sum.map id e)).matrix_ack_membership hn hN
  let ρ : (Λ ⊕ U) ⊕ (P × Fin z ⊕ Fin z) → Λ ⊕ U ⊕ (P × Fin z ⊕ Fin z) := Equiv.sumAssoc ..
  refine ⟨fun v => Sum.elim (fun u => ∃ a, e a = u) (lv v), fun v c w => op v c fun l => w (ρ l),
    fun v c => ZeroRelativeInequalityAtSubmodule.comp (h1 v c) _, ?_, fun x => ?_⟩
  · rw [mul_add]
    simp only [inl_identity_relative_inequality_at, Sum.elim_inl, Sum.elim_inr, add_assoc]
    rw [sum_add_distrib]
    refine add_le_add (sum_le_card_nsmul _ _ _ fun v _ => ?_) (le_trans (sum_le_sum fun v _ => ?_) h2)
    · exact (dep_le_pow e fun u ⟨a, h⟩ => ⟨a, trivial, h⟩).trans_eq card_identity_cond_nonempty_of_card_le
    · rw [← add_assoc, ← inl_identity_relative_inequality_at (lv v)]
      exact Nat.add_le_add_left (cand_le fun c hc h => hc (by rw [h]; rfl)) _
  have hi : Function.Injective (Prod.map (id : V → V) e) := Function.injective_id.prodMap e.injective
  rw [hf, ← sum_identity_tactic_sign_type, ← range_identity_tactic_sign_type (0 : 𝓦.W) _ hi, elim_gt_equality_gadgets, ← sum_identity_tactic_sign_type]
  refine sum_congr rfl fun y _ => ?_
  have k := h3 fun v => Sum.elim (x v) fun u => y (v, u)
  have e1 : (fun v l => Sum.elim (x v) (fun u => y (v, u)) (Sum.map id e l)) =
      fun v => Sum.elim (x v) fun u => y (Prod.map id e (v, u)) := by ext v (l | l) <;> rfl
  have e2 : ∀ (y' : V → P × Fin z ⊕ Fin z → 𝓦.W) v, (fun l => Sum.elim (x v) (Sum.elim (fun u => y (v, u)) (y' v))
      (ρ l)) = Sum.elim (Sum.elim (x v) fun u => y (v, u)) (y' v) := fun y' v => by ext ((l | l) | l) <;> rfl
  simp only [e1] at k
  rw [k, sum_mul, mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  simp only [e2, Sum.forall, Sum.elim_inl, Sum.elim_inr, ← mul_identity_tactic_sign_type, prod_mul_distrib, prod_identity, Prod.forall,
    Prod.exists, Prod.map_apply, id, Prod.mk.injEq, exists_and_left, exists_eq_left]
  ring

variable {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] {f₁ : G₁ → Equiv.Perm H} {d β ld lam : ℕ}

abbrev ProdMapInProof (z β : ℕ) (H G₁ : Type) := ((Fin z × H) × Bool × Fin β) ⊕ ((H × G₁) × Fin z ⊕ Fin z)

def CardConditionEqualityGadgets {P₀ : Type} [Fintype P₀] (f₁ : G₁ → Equiv.Perm H) (flagCardCondition : P₀ → Bool → H) (β C : ℕ) (al : P₀ → ℕ) (r : ℕ)
    (be : H × G₁ → ℕ) : Prop :=
  ∀ (𝓦 : ZeroRelativeInequalityAtSubmodule) (Λ : Type) (z : ℕ) (cl : P₀ → Bool → Fin z → Λ), (∀ p, al p ≤ z) → C * (∑ p, al p + 1) ≤ z →
    ∃ lv, ∃ op : H → Fin z → _, RelativeInequalityAtFinrankCondition (𝓦 := 𝓦) (U := ProdMapInProof z β H G₁)
      (card H * (2 * β * card H + 1) * (C * (∑ p, al p + 1)))
      (fun x : H → Λ → 𝓦.W => adjoinEqTop (∀ p (j : Fin z), j < al p →
        x (flagCardCondition p false) (cl p false j) = x (flagCardCondition p true) (cl p true j)))
      (fun w => SubmoduleCompletion (condInProof f₁) be (fun v s => w v (.inr (.inr (.inl s)))) ∧
        AddLeAddLeftCondition (fun _ u t => Sum.inr (Sum.inl (u, t))) r w) lv op

lemma card_bound_card_condition {P₀ : Type} [Fintype P₀] {flagCardCondition : P₀ → Bool → H} {h : ℕ} (hC : SubmoduleResidueField f₁ d β ld lam)
    (hh : ∀ b u, #{p | flagCardCondition p b = u} ≤ h) : ∃ C : ℕ, ∀ al : P₀ → ℕ, ∃ (r : ℕ) (be : H × G₁ → ℕ),
    r ≤ C * (∑ p, al p + 1) ∧ (∀ p, be p ≤ C * (∑ p, al p + 1)) ∧
    card G₁ * ∑ u, ∑ i, be (u, i) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2)) ≤
      2 * lam * h * ∑ p, al p ^ 2 + C ∧ CardConditionEqualityGadgets f₁ flagCardCondition β C al r be := by
  obtain ⟨C, hC⟩ := hC
  refine ⟨C, fun al => ?_⟩
  obtain ⟨r, be, h0, h1, h2, h3⟩ := hC (Σ p, Fin (al p)) (flagCardCondition ·.1 false) (flagCardCondition ·.1 true)
  simp only [Fintype.card_sigma, Fintype.card_fin] at h0 h1 h3
  refine ⟨r, be, h0, h1, h2.trans ?_, fun 𝓦 Λ z cl hz hz' => ?_⟩
  · have k : ∀ b, ∑ u, subgroupEquivEval (fun t : Σ p, Fin (al p) => flagCardCondition t.1 b = u) ^ 2 ≤ h * ∑ p, al p ^ 2 := fun b => by
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      refine (sum_le_sum fun u _ => (le_of_eq ?_).trans ((sum_bound_grind_perm (flagCardCondition · b = u) fun p => (al p : ℝ)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hh b u)) (sum_nonneg fun _ _ => by positivity)))).trans
        (le_of_eq ?_)
      · rw [sum_identity_cond_nonempty_of_card_le, Fintype.sum_sigma]; simp [apply_ite Finset.card]
      · rw [← mul_sum, sum_comm]; simp
    nlinarith [Nat.mul_le_mul_left lam (add_le_add (k false) (k true))]
  obtain ⟨g, hg, he⟩ := h3 𝓦 Λ (fun t => cl t.1 false (t.2.castLE (hz _))) fun t => cl t.1 true (t.2.castLE (hz _))
  have hr := h0.trans hz'
  obtain ⟨lv, op, k1Impl, k2Impl, k3⟩ := exists_card_submodule_completion hg (fun p => (h1 p).trans hz') hz'
    (((Fin.castLEEmb hr).prodMap (.refl H)).prodMap (.refl (Bool × Fin β)))
    (fun y => ∀ (q : Fin r × H) v t, y v (q, true, t) = y (v + q.2) (q, false, t))
    (f := fun x => adjoinEqTop (∀ p (j : Fin z), j < al p → x (flagCardCondition p false) (cl p false j) = x (flagCardCondition p true) (cl p true j)))
    fun x => by
      simp only [prod_identity] at he
      refine Eq.trans (propext_exacts_eq ⟨fun h t => ?_, fun h p j hj => ?_⟩) (he x)
      exacts [h _ _ t.2.2, h ⟨p, j, hj⟩]
  refine ⟨lv, op, k1Impl, k2Impl.trans ?_, fun x => (k3 x).trans (sum_congr rfl fun y _ => ?_)⟩
  · rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2 * β * card H) h0]
  · exact congrArg _ (propext_exacts_eq (and_congr Iff.rfl
      ⟨fun H u hu => H (⟨u.1, hu⟩, u.2), fun H q => H (q.1.castLE hr, q.2) q.1.2⟩))

lemma mono_condition_gt_card_condition [Fact (2 ≤ z)] {Γ : RealDepData (Fin z) z} {R T α : Type} {c : ℕ} {ν : (R → F) → T} (h : MonoCondition Γ c ν)
    {p : T → Prop} (hp : ∀ ω, p (ν ω)) (g : ∀ s, p s → α) : MonoCondition Γ c fun ω => g (ν ω) (hp ω) :=
  (h.map fun s => if hs : p s then g s hs else g (ν 0) (hp 0)).congr fun ω => by simp [hp ω]

lemma submodule_completion_gt {P₀ : Type} [Fintype P₀] {flagCardCondition : P₀ → Bool → H} {C : ℕ} {ratFuncEqTop : (P₀ → ℕ) → ℕ}
    {be : (P₀ → ℕ) → H × G₁ → ℕ} (hp : ∀ al, CardConditionEqualityGadgets f₁ flagCardCondition β C al (ratFuncEqTop al) (be al)) {𝒜 : SubmoduleFinAttributeCandData} {X X' R Λ : Type}
    [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) {c c₁ N N' : ℕ} {TwoFamGenSymData : (R → F) → Prop}
    {V : (R → F) → (𝒜.submoduleSlotsIdle → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame} {q : (R → F) → (X → Λ → 𝒜.W) → Prop} {al : X' → (R → F) → P₀ → ℕ}
    (ho : ∀ o, MonoCondition 𝒜.Γ c₁ (al o)) {cl : X' → P₀ → Bool → Fin 𝒜.z → Λ} (h1 : ∀ o ω p, al o ω p ≤ 𝒜.z)
    (h2 : ∀ o ω, C * (∑ p, al o ω p + 1) ≤ 𝒜.z) (hN : ∀ ω, TwoFamGenSymData ω → ∑ o, C * (∑ p, al o ω p + 1) ≤ N')
    (h : MvPolynomialMvPolynomialIdentity 𝒜 c N TwoFamGenSymData V fun ω a => adjoinEqTop (q ω a ∧ ∀ o p (j : Fin 𝒜.z), j < al o ω p →
      a (ε (o, flagCardCondition p false)) (cl o p false j) = a (ε (o, flagCardCondition p true)) (cl o p true j))) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (μ : Λ → Λ') (padicIntDistinct : H → (H × G₁) × Fin 𝒜.z → Λ')
      (isUnitComap : H → Fin 𝒜.z × H → Bool × Fin β → Λ'),
      MvPolynomialMvPolynomialIdentity 𝒜 (c + c₁ + (2 * card H + 2 * β + card (H × G₁) + 9)) (N + card H * (2 * β * card H + 1) * N') TwoFamGenSymData V
        fun ω (a : X → Λ' → 𝒜.W) => adjoinEqTop ((q ω (fun x l => a x (μ l)) ∧
          ∀ o, SubmoduleCompletion (condInProof f₁) (be (al o ω)) fun v s => a (ε (o, v)) (padicIntDistinct v s)) ∧
          ∀ o, AddLeAddLeftCondition isUnitComap (ratFuncEqTop (al o ω)) fun v => a (ε (o, v))) := by
  choose lv op hg using fun o (s : P₀ → ℕ) (hs : (∀ p, s p ≤ 𝒜.z) ∧ C * (∑ p, s p + 1) ≤ 𝒜.z) =>
    hp s 𝒜.relativeInequalityAtEqualityGadgets Λ 𝒜.z (cl o) hs.1 hs.2
  have hU : SubringIsomorphic 𝒜.z (card H + 2 * β + card (H × G₁) + 6) (ProdMapInProof 𝒜.z β H G₁) :=
    (SubringIsomorphic.mpr_in_proof (SubringIsomorphic.inl_mem_inr (SubringIsomorphic.inl_mem_inr SubringIsomorphic.fin (SubringIsomorphic.coeff_eq_support H)) (SubringIsomorphic.coeff_eq_support _)) (SubringIsomorphic.mpr_in_proof (SubringIsomorphic.inl_mem_inr (SubringIsomorphic.coeff_eq_support _) SubringIsomorphic.fin) SubringIsomorphic.fin)).mono
      (by simp; omega)
  have s := MvPolynomialMvPolynomialIdentity.op_mv_polynomial_relative_inequality_at (Q := Unit) (SubmoduleParSubalgebraMatrixBindData := fun ω a => adjoinEqTop (q ω a)) (N' := card H * (2 * β * card H + 1) * N') hU
    (SubringIsomorphic.fin.mono (by omega)) (fun _ v o => ε (o, v)) (fun _ _ _ _ h => congrArg Prod.fst (ε.injective h))
    (fun _ o v u => mono_condition_gt_card_condition (ho o) (fun ω => ⟨h1 o ω, h2 o ω⟩) fun s hs => lv o s hs v u)
    (fun _ o v u => mono_condition_gt_card_condition (ho o) (fun ω => ⟨h1 o ω, h2 o ω⟩) fun s hs => op o s hs v u)
    (fun _ o ω => hg o (al o ω) ⟨h1 o ω, h2 o ω⟩)
    (fun ω hω => by rw [Fintype.sum_unique, ← mul_sum]; exact Nat.mul_le_mul_left _ (hN ω hω))
    (h.congr fun ω a => by simp only [Fintype.prod_unique, prod_identity, mul_identity_tactic_sign_type])
  refine ⟨_, _, Sum.inl, fun v s => .inr (((), v), .inr (.inl s)), fun v u t => .inr (((), v), .inl (u, t)),
    (s.mono (by rw [Fintype.card_prod Unit, Fintype.card_unit]; omega) le_rfl).congr fun ω a => ?_⟩
  simp only [mul_identity_tactic_sign_type, Unique.forall_iff, forall_and, and_assoc]
  rfl

end UnusedVariablesUnusedSectionVarsTheory

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
