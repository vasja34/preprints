-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ComapSubmoduleIdentity
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.EvalLePow

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

def DepthCondition (O : Option MemConstMaxMaxData) (F : TensorValuation P) : Prop := ∀ O' ∈ O, F.DistLeAdd O'

private theorem DepthCondition.comap_submodule {Q : Type} {O : Option MemConstMaxMaxData} {F : TensorValuation P} (hF : F.DepthCondition O) (f : Q → P) :
    (F.comapSubmodule f).DepthCondition O := fun O' h => DistLeAdd.comap_submodule (hF O' h) f

private theorem comap_submodule_eq_elim {Z Ω : Type} [Fintype Ω] {O : Option MemConstMaxMaxData} (hF : F.DepthCondition O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.DepthCondition O ∧ G.comapSubmodule Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  have ext : ∃ G : TensorValuation (P ⊕ Z), G.DepthCondition O ∧ G.comapSubmodule Sum.inl = F ∧
      ∀ x : LabelledTensor (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comapSubmodule (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.comap_submodule_identity_eval_le_pow w hw hw1 σ).imp fun _ h => ⟨by simp [DepthCondition], h⟩
    | some O =>
      exact (F.comap_submodule_identity_mem_const_max_max_data O (hF O rfl) w hw hw1 σ).imp fun _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, h.2⟩
  obtain ⟨G, hG, elimPos, hle⟩ := ext
  refine ⟨G, hG, elimPos, fun a b => ?_⟩
  refine (div_le_div_of_nonneg_right (hle (labelledTensor (equalityTensor (A := Bool) univ) ![a, b]))
    (Real.log_nonneg one_le_two)).trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_div_assoc, ← F.comap_submodule_identity_tensor_valuation]
  rfl

private noncomputable def measureDepthCondition (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem ncard_card {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (mul_le_of_le_one_left hN'.le hr.2)
  refine ⟨⌈r * N⌉₊ / N, (le_div_iff₀ hN').2 (Nat.le_ceil _), ?_, fun a b => ?_⟩
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hr.1 hN'.le)).le
  · have hsplit : ∀ ω : Fin N, (if ω.val < ⌈r * N⌉₊ then a else b) =
        b + if ω.val < ⌈r * N⌉₊ then a - b else 0 := fun ω => by split_ifs <;> ring
    simp only [hsplit]
    rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, Fin.card_filter_val_lt, min_eq_right hk,
      card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    field_simp
    ring

private def algebraMapIdentity : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def finrankExpDepthCondition : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem elim_le_finrank_exp (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (algebraMapIdentity a) (Sum.elim id (measureDepthCondition N ω) a) ≤ F.finrankExpDepthCondition a := by
  rcases a with p | ⟨p, q, r⟩
  · simp [algebraMapIdentity, finrankExpDepthCondition, F.value_eq_zero_algebra_map_identity]
  · simp only [algebraMapIdentity, finrankExpDepthCondition, measureDepthCondition, Sum.elim_inr]
    split_ifs
    exacts [le_rfl, (F.value_eq_zero_algebra_map_identity p).trans_le (F.value_nonneg_comap_submodule p q)]

private theorem comap_submodule_eq_finrank_exp {O : Option MemConstMaxMaxData} (hF : F.DepthCondition O) {N : ℕ} (hN : 0 < N) :
    ∃ G : TensorValuation (P ⊕ P × P × ℝ), G.DepthCondition O ∧ G.comapSubmodule Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.finrankExpDepthCondition a + F.d (algebraMapIdentity a) (algebraMapIdentity b) + F.finrankExpDepthCondition b) ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw1 : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by simp [hN'.ne']
  obtain ⟨G, hG, elimPos, hle⟩ := F.comap_submodule_eq_elim hF (fun _ : Fin N => 1 / N) (fun _ => by positivity) hw1 (measureDepthCondition N)
  refine ⟨G, hG, elimPos, fun a b => ?_, fun p q r hr => ?_⟩
  · refine ((hle a b).trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity))).trans_eq
      (by rw [← sum_mul, hw1, one_mul])
    have ha := F.elim_le_finrank_exp N ω a
    have hb := F.elim_le_finrank_exp N ω b
    have t₁ := F.add_bound_comap_submodule (Sum.elim id (measureDepthCondition N ω) a) (algebraMapIdentity a) (Sum.elim id (measureDepthCondition N ω) b)
    have t₂ := F.add_bound_comap_submodule (algebraMapIdentity a) (algebraMapIdentity b) (Sum.elim id (measureDepthCondition N ω) b)
    rw [F.or_comm_eq] at ha
    linarith
  · obtain ⟨s, hs₁, hs₂, hs⟩ := ncard_card hN hr
    have h₁ := hle (.inl p) (.inr (p, q, r))
    have h₂ := hle (.inr (p, q, r)) (.inl q)
    simp only [Sum.elim_inl, Sum.elim_inr, id, measureDepthCondition, apply_ite (F.d p), apply_ite (F.d · q), F.value_eq_zero_algebra_map_identity, hs] at h₁ h₂
    have hd := F.value_nonneg_comap_submodule p q
    constructor <;> nlinarith

theorem comap_submodule_eq_icc (O : Option MemConstMaxMaxData) (hF : F.DepthCondition O) :
    ∃ G : TensorValuation (P ⊕ P × P × ℝ), G.DepthCondition O ∧ G.comapSubmodule Sum.inl = F ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG elimPos hbdImpl hdivImpl using fun n : ℕ => F.comap_submodule_eq_finrank_exp hF n.succ_pos
  obtain ⟨H, hH, hmodImpl⟩ := exists_tendsto_filter (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => hbdImpl n a b⟩
  have hComapSubmoduleIdentityDepthCondition : H.comapSubmodule Sum.inl = F := by
    ext x
    refine tendsto_nhds_unique (hH { x with y := Sum.inl ∘ x.y }) (tendsto_const_nhds.congr fun n => ?_)
    rw [← elimPos n]
    rfl
  refine ⟨H, fun O' h => hmodImpl O' (.of_forall fun n => hG n O' h), hComapSubmoduleIdentityDepthCondition, fun p q r hr => ?_⟩
  have hErrBound : Tendsto (fun n : ℕ => (r + 1 / (n.succ : ℝ)) * F.d p q) (hyperfilter ℕ) (𝓝 ((r + 0) * F.d p q)) := by
    refine ((tendsto_const_nhds.add ?_).mul_const _).mono_left Nat.hyperfilter_le_atTop
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h₁ := le_of_tendsto_of_tendsto' (tendsto_gt_label_space_geometry hH _ _) hErrBound fun n => (hdivImpl n p q r hr).1
  have h₂ := le_of_tendsto' (tendsto_gt_label_space_geometry hH _ _) fun n => (hdivImpl n p q r hr).2
  have triImpl := H.add_bound_comap_submodule (.inl p) (.inr (p, q, r)) (.inl q)
  rw [← H.comap_submodule_identity_tensor_valuation, hComapSubmoduleIdentityDepthCondition] at triImpl
  constructor <;> linarith

private inductive VarNatNegPairCases (P : Type) : Type
  | of (p : P)
  | a_mem_intermediate_field (a b : VarNatNegPairCases P) (r : ℝ)

private def VarNatNegPairCases.depth : VarNatNegPairCases P → ℕ
  | .of _ => 0
  | .a_mem_intermediate_field a b _ => max a.depth b.depth + 1

private def VarNatNegPairCases.matrixEqCard : VarNatNegPairCases P → P
  | .of p => p
  | .a_mem_intermediate_field a _ _ => a.matrixEqCard

private def VarNatNegPairCases.inlBound (n : ℕ) : VarNatNegPairCases P → VarNatNegPairCases P ⊕ VarNatNegPairCases P × VarNatNegPairCases P × ℝ
  | .of p => .inl (.of p)
  | .a_mem_intermediate_field a b r => if max a.depth b.depth + 1 ≤ n then .inl (.a_mem_intermediate_field a b r) else .inr (a, b, r)

private theorem VarNatNegPairCases.inl_bound_eq_inl {n : ℕ} {t : VarNatNegPairCases P} (h : t.depth ≤ n) : t.inlBound n = .inl t := by
  cases t with
  | of p => rfl
  | a_mem_intermediate_field a b r => exact ite_eq_left h

private def InsertUnionCondition (n : ℕ) (H K : TensorValuation (VarNatNegPairCases P)) : Prop :=
  ∀ x : LabelledTensor (VarNatNegPairCases P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem InsertUnionCondition.matrix_identity_depth_condition {n : ℕ} {H K : TensorValuation (VarNatNegPairCases P)} (h : InsertUnionCondition n H K) {a b : VarNatNegPairCases P} (ha : a.depth ≤ n)
    (hb : b.depth ≤ n) : H.d a b = K.d a b :=
  congrArg (· / Real.log 2) (h (labelledTensor _ ![a, b]) fun v => by fin_cases v <;> assumption)

private theorem mul_identity_flat_prod_sum {O : Option MemConstMaxMaxData} (n : ℕ) (H : {H : TensorValuation (VarNatNegPairCases P) // H.DepthCondition O}) :
    ∃ K : {H : TensorValuation (VarNatNegPairCases P) // H.DepthCondition O}, InsertUnionCondition n K.1 H.1 ∧
      ∀ a b : VarNatNegPairCases P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.a_mem_intermediate_field a b r) = r * H.1.d a b ∧ K.1.d (.a_mem_intermediate_field a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, elimPos, hdivImpl⟩ := H.1.comap_submodule_eq_icc O H.2
  refine ⟨⟨G.comapSubmodule (VarNatNegPairCases.inlBound n), hG.comap_submodule _⟩, fun x hx => ?_, fun a b hn r hr => ?_⟩
  · have hy : VarNatNegPairCases.inlBound n ∘ x.y = Sum.inl ∘ x.y := funext fun v => VarNatNegPairCases.inl_bound_eq_inl (hx v)
    rw [← elimPos]
    exact congrArg (fun y => G.val { x with y := y }) hy
  · have hnew : (VarNatNegPairCases.a_mem_intermediate_field a b r).inlBound n = .inr (a, b, r) := ite_eq_right (by omega)
    simp only [comap_submodule_identity_tensor_valuation, hnew, VarNatNegPairCases.inl_bound_eq_inl (show a.depth ≤ n by omega),
      VarNatNegPairCases.inl_bound_eq_inl (show b.depth ≤ n by omega)]
    exact hdivImpl a b r hr

theorem comap_submodule_identity_option (O : Option MemConstMaxMaxData) (hF : F.DepthCondition O) :
    ∃ (Q : Type) (G : IccMaxData Q) (i : P → Q), G.toTensorValuation.comapSubmodule i = F ∧ G.toTensorValuation.DepthCondition O := by
  choose next hagreeImpl hdivImpl using mul_identity_flat_prod_sum (P := P) (O := O)
  let S : ℕ → {H : TensorValuation (VarNatNegPairCases P) // H.DepthCondition O} := Nat.rec ⟨F.comapSubmodule VarNatNegPairCases.matrixEqCard, hF.comap_submodule _⟩ next
  have intermediate_field_algebraic_numbers : ∀ n m, n ≤ m → InsertUnionCondition n (S m).1 (S n).1 := fun n m h x hx => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (hagreeImpl m (S m) x fun v => (hx v).trans h).trans ih
  obtain ⟨G, hvalImpl, hmodImpl⟩ := exists_tendsto_nhds_unique_tendsto_const (l := atTop) (fun n => (S n).1)
    (fun x => (S (univ.sup fun v => (x.y v).depth)).1.val x) fun x => tendsto_const_nhds.congr' <|
      (eventually_ge_atTop _).mono fun m hm =>
        (intermediate_field_algebraic_numbers _ m hm x fun v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  have hG : ∀ n, InsertUnionCondition n G (S n).1 := fun n x hx => by
    rw [hvalImpl]
    exact (intermediate_field_algebraic_numbers _ n (Finset.sup_le fun v _ => hx v) x fun v =>
      le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  refine ⟨VarNatNegPairCases P, ⟨G, VarNatNegPairCases.a_mem_intermediate_field, fun a b r hr => ?_⟩, VarNatNegPairCases.of, ?_,
    fun O' h => hmodImpl O' (.of_forall fun n => (S n).2 O' h)⟩
  · have ha := le_max_left a.depth b.depth
    have hb := le_max_right a.depth b.depth
    rw [(hG _).matrix_identity_depth_condition ha hb, (hG _).matrix_identity_depth_condition (b := .a_mem_intermediate_field a b r) (Nat.le_succ_of_le ha) le_rfl,
      (hG _).matrix_identity_depth_condition (a := .a_mem_intermediate_field a b r) le_rfl (Nat.le_succ_of_le hb)]
    exact hdivImpl _ (S _) a b rfl r hr
  · ext x
    exact hG 0 { x with y := VarNatNegPairCases.of ∘ x.y } fun _ => le_rfl

theorem is_galois_le_finrank : ∃ (Q : Type) (G : IccMaxData Q) (i : P → Q), G.toTensorValuation.comapSubmodule i = F :=
  let ⟨Q, G, i, h, _⟩ := F.comap_submodule_identity_option none (by simp [DepthCondition]); ⟨Q, G, i, h⟩

theorem comap_submodule_identity_depth_condition {O : MemConstMaxMaxData} (hF : F.DistLeAdd O) :
    ∃ (Q : Type) (G : IccMaxData Q) (i : P → Q), G.toTensorValuation.comapSubmodule i = F ∧ G.DistLeAdd O :=
  let ⟨Q, G, i, h, h'⟩ := F.comap_submodule_identity_option (some O) (fun _ h => Option.some.inj h ▸ hF); ⟨Q, G, i, h, h' O rfl⟩

end TensorValuation

end ArithmeticProofFramework
