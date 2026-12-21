-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.ScalarColumnImage
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.MaximalIdealIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory

def subgroupEquivTypePerm {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) : Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def subgroupEquivEquiv {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) : subgroupEquivTypePerm T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (subgroupEquivTypePerm T).subtype

theorem type_gt {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ} (σ : Equiv.Perm (Fin n))
    (e : Fin n → ∀ v, X v → X v) (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) : zMemRange c T n τ (fun v k => e k v (z v (σ k))) = zMemRange c T n τ z := by
  have hcnt (v : V) : logLeFinrank (c v) (fun k => e k v (z v (σ k))) = logLeFinrank (c v) (z v) := by
    rw [← card_equiv_gt (c v) (z v) σ]
    exact funext fun _ => card_equiv_equiv_eq fun k => by rw [hc]
  by_cases h : ∀ v, logLeFinrank (c v) (z v) = τ v
  · rw [ite_eq_left_eq _ _ h, ite_eq_left_eq _ _ fun v => (hcnt v).trans (h v), tensorPower, tensorPower,
      ← σ.prod_comp univ (fun k => T fun v => z v k) (by simp)]
    exact prod_congr rfl fun k _ => hT k fun v => z v (σ k)
  · rw [value_eq_zero_matrix _ _ h, value_eq_zero_matrix _ _ fun h' => h fun v => (hcnt v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : FilteredColumnSystem BinaryIndex ρ κ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

def equivPermTypePerm (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (MoveCarrierLocal ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem equiv_perm_eq_inl_lab (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : UniformDyadicSample I j) (v : MoveCarrier E) :
    equivPermTypePerm g (inlLab s I E j r i ω v) = inlLab s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem equiv_perm_identity_type_perm (g : Equiv.Perm (Fin (2 ^ j))) (z : MoveCarrier E → MoveCarrierLocal ρ κ I j) :
    tendstoGtElimDistinct s I E j (fun v => equivPermTypePerm g (z v)) = tendstoGtElimDistinct s I E j z := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun ω => ?_).symm
  have h : z = inlLab s I E j r i ω ↔ (fun v => equivPermTypePerm g (z v)) = inlLab s I E j r i (g • ω) := by
    simp only [funext_iff, ← equiv_perm_eq_inl_lab, Equiv.apply_eq_iff_eq]
  by_cases hz : z = inlLab s I E j r i ω
  · exact (ite_eq_left hz).trans (ite_eq_left (h.1 hz)).symm
  · exact (ite_eq_right hz).trans (ite_eq_right (mt h.2 hz)).symm

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (Fin n → MoveCarrierLocal ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => equivPermTypePerm (g k))

theorem move_mem_subgroup_equiv (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ subgroupEquivTypePerm (moveCarrier s I E j n τ) :=
  type_gt σ (fun k _ => equivPermTypePerm (g k)) (fun k => equiv_perm_identity_type_perm (g k)) fun _ _ _ => rfl

omit [Fintype ρ] [Fintype κ] in
theorem move_eq_eval_identity (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) (r : Fin n → ρ) (i : Fin n → κ)
    (ω : Fin n → UniformDyadicSample I j) (v : MoveCarrier E) : move σ g (evalIdentityPostNode s E r i ω v) =
      evalIdentityPostNode s E (fun k => r (σ k)) (fun k => i (σ k)) (fun k => g k • ω (σ k)) v :=
  funext fun _ => equiv_perm_eq_inl_lab ..

theorem z_mod_identity_type_perm (b : Bool) {x x' : MoveCarrier E → Fin n → MoveCarrierLocal ρ κ I j} (hx : moveCarrier s I E j n τ x ≠ 0)
    (hx' : moveCarrier s I E j n τ x' ≠ 0) : ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := eval_identity_identity_scalar_column_image hx
  obtain ⟨r', i', ω', ho', rfl⟩ := eval_identity_identity_scalar_column_image hx'
  obtain ⟨σ, hσ⟩ := exists_equiv_perm_log_neg_mul_log ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, (move_eq_eval_identity ..).trans (funext fun k => ?_)⟩
  have hk := hσ k
  rcases b with _ | _ <;> simp only [comapDistinct] at hk <;> simp only [evalIdentityPostNode, inlLab, hg, hk]

omit [Fintype ρ] [Fintype κ] in
theorem i_identity_type_perm {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → UniformDyadicSample I j}
    (h : evalIdentityPostNode s E r i ω (.inl false) = evalIdentityPostNode s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  simp only [funext_iff, evalIdentityPostNode, inlLab, Prod.mk.injEq, Sum.inl.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => UniformDyadicSample.injective_cm_field_properties (funext (h k).2)⟩

omit [Fintype ρ] [Fintype κ] in
theorem r_identity {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → UniformDyadicSample I j}
    (h : evalIdentityPostNode s E r i ω (.inl true) = evalIdentityPostNode s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  simp only [funext_iff, evalIdentityPostNode, inlLab, Prod.mk.injEq, Sum.inr.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => UniformDyadicSample.injective_cm_field_properties (funext (h k).2)⟩

theorem value_pos_tag_condition (j : ℕ) : 0 < derivMemW j := Real.sqrt_pos.2 (by positivity)

theorem inl_inr_identity_type_perm (E : Finset ℝ) (j : ℕ) (L : ℝ) : inlInrLocal E j L = inlInrEquivPermRangeChainData (fun e : E => e * derivMemW j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem subgroup_equiv_gt (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (hM0Impl : 0 ≤ M) (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M)
    (h : moveCarrier s I E j n τ ≠ 0) : EquivPermRangeChainData (moveCarrier s I E j n τ) (fun e : E => e * derivMemW j) (M * derivMemW j)
      (subgroupEquivTypePerm (moveCarrier s I E j n τ)) (subgroupEquivEquiv _) where
  ne := h
  valueNonnegBoxStartData := mul_nonneg hM0Impl (value_pos_tag_condition j).le
  range e := ⟨mul_nonneg (hM e e.2).1 (value_pos_tag_condition j).le, mul_le_mul_of_nonneg_right (hM e e.2).2 (value_pos_tag_condition j).le⟩
  zXConditionY x x' hx hx' ho e := by
    obtain ⟨r, i, ω, -, rfl⟩ := eval_identity_identity_scalar_column_image hx
    obtain ⟨r', i', ω', -, rfl⟩ := eval_identity_identity_scalar_column_image hx'
    obtain ⟨rfl, rfl⟩ := i_identity_type_perm ho
    rfl
  chain x x' hx hx' e e' hee he := by
    obtain ⟨r, i, ω, -, rfl⟩ := eval_identity_identity_scalar_column_image hx
    obtain ⟨r', i', ω', -, rfl⟩ := eval_identity_identity_scalar_column_image hx'
    funext k
    obtain ⟨hi, hl⟩ := Prod.mk.inj (congrFun he k)
    obtain hi : i k = i' k := Sum.inl_injective hi
    rw [← hi] at hl
    simp only [evalIdentityPostNode, inlLab, ← hi]
    rw [UniformDyadicSample.lab_identity_uniform_dyadic_samples (hmono _ (le_of_mul_le_mul_right hee (value_pos_tag_condition j))) hl]
  inv g := g.2
  trans b _ _ hx hx' :=
    let ⟨σ, g, hg⟩ := z_mod_identity_type_perm b hx hx'
    ⟨⟨_, move_mem_subgroup_equiv σ g⟩, hg⟩

end ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
