-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.FinrankBoundIffToSubring
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {V : Type} [Fintype V] [DecidableEq V]



theorem s_sup_bound_cat_ite_eq_left (φ : GNonnegMonoGNonnegData V) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => f v (x v)) (h2 : ∀ x, ¬(∀ v, p v (x v)) → S x = 0) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) : φ.sSupGNonnegSSup S ws ≤ φ.sSupGNonnegSSup T wt := by
  have h : PolynomialCondition S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v) :=
    (PolynomialCondition.refl_impl _ _).comap_submodule f p h1 h2 fun _ _ => sum_le_sum fun _ _ => hw _ _
  refine φ.s_bound_ite_apply_res h0 fun n τ hp => φ.add_le_mul_padic_tensor_valuations (PolynomialCondition.z_mem_range (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.finrank_eq_submodule n

structure InjInjectiveCatData (V : Type) : Type 1 where
  U : Type
  X : Type
  [catInProof : Fintype U]
  [hFinitePlaceIdentity : Fintype X]
  c : U → ℚ
  l : U → V → X
  inj : Function.Injective l

attribute [instance] InjInjectiveCatData.catInProof InjInjectiveCatData.hFinitePlaceIdentity

namespace InjInjectiveCatData
variable (N : InjInjectiveCatData V)

def evalEqSum (z : V → N.X) : ℚ := open Classical in ∑ u, if z = N.l u then N.c u else 0

theorem sum_eq_single_ite_eq_right_eq (u : N.U) : N.evalEqSum (N.l u) = N.c u := by
  rw [evalEqSum, sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp), ite_eq_left rfl]

variable {N} in
theorem z_identity_cat_ite_eq_left {z : V → N.X} (h : N.evalEqSum z ≠ 0) : ∃ u, z = N.l u := by
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, ite_ne_right_iff_finrank_bound_iff_to_subring hu⟩

variable {N} in
theorem value_ne_zero_s_inf_integral (h : ∃ u, N.c u ≠ 0) : N.evalEqSum ≠ 0 :=
  let ⟨u, hu⟩ := h
  Function.ne_iff.2 ⟨N.l u, N.sum_eq_single_ite_eq_right_eq u ▸ hu⟩

def val (φ : GNonnegMonoGNonnegData V) (o : V) (w : N.X → ℝ) : ℝ := φ.sSupGNonnegSSup N.evalEqSum fun v a => if v = o then w a else 0

variable {N} {N' : InjInjectiveCatData V} (φ : GNonnegMonoGNonnegData V) (o : V)

private theorem matrix_eq_range_cat_ite_eq_left {A : Type} (w : A → ℝ) (x : V → A) : ∑ v, (if v = o then w (x v) else 0) = w (x o) := by
  simp

theorem add_bound_cat_ite_eq_left (h0 : ∃ u, N.c u ≠ 0) {w w' : N.X → ℝ} {c : ℝ} (h : ∀ u, w (N.l u o) ≤ w' (N.l u o) + c) :
    N.val φ o w ≤ N.val φ o w' + c := by
  refine φ.s_sup_bound_max_absolute_value (value_ne_zero_s_inf_integral h0) fun x hx => ?_
  obtain ⟨u, rfl⟩ := z_identity_cat_ite_eq_left hx
  rw [matrix_eq_range_cat_ite_eq_left, matrix_eq_range_cat_ite_eq_left]
  exact h u

theorem valuation_le_mul_cat_ite_eq_left (e : N'.U → N.U) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk : ∀ u, (∀ v, ∃ u', N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) ≤ w (N.l (e u) o)) : N'.val φ o w' ≤ N.val φ o w := by
  classical
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => hl u u' v (by rw [h]))
  set A : V → N'.X → N.X → ℤ := fun v a b => if ∃ u, N'.l u v = a ∧ N.l (e u) v = b then 1 else 0 with hA
  have hkeyImpl (x : V → N'.X) (u : N.U) : (∀ v, A v (x v) (N.l u v) ≠ 0) ↔ ∃ u', e u' = u ∧ x = N'.l u' := by
    simp only [hA, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨u', rfl⟩ := hk u fun v => (h v).imp fun _ h' => h'.2
      refine ⟨u', rfl, funext fun v => ?_⟩
      obtain ⟨u'', h1, h2⟩ := h v
      exact h1.symm.trans (hl _ _ v h2)
    · rintro ⟨u', rfl, rfl⟩ v
      exact ⟨u', rfl, rfl⟩
  have hprodImpl (x : V → N'.X) (u : N.U) :
      ∏ v, (A v (x v) (N.l u v) : ℚ) = if ∃ u', e u' = u ∧ x = N'.l u' then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun v _ => by
        have := (hkeyImpl x u).2 h v
        simp only [hA] at this ⊢
        rw [ite_eq_left (ite_ne_right_iff.1 this).1, Int.cast_one]
    · obtain ⟨v, hvImpl⟩ := not_forall.1 (mt (hkeyImpl x u).1 h)
      exact prod_eq_zero (mem_univ v) (by rw [not_not.1 hvImpl, Int.cast_zero])
  refine φ.s_sup_bound A (fun x => ?_) (value_ne_zero_s_inf_integral h0) fun x z hz hx => ?_
  · have h1 : applyTensorMaps (fun v a b => (A v a b : ℚ)) N.evalEqSum x = ∑ u, (∏ v, (A v (x v) (N.l u v) : ℚ)) * N.c u := by
      simp only [applyTensorMaps, evalEqSum, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
    rw [h1, evalEqSum]
    refine Fintype.sum_of_injective e he _ _ (fun u hu => ?_) fun u => ?_
    · rw [hprodImpl, ite_eq_right (fun ⟨u', h, _⟩ => hu ⟨u', h⟩), zero_mul]
    · simp only [hprodImpl, he.eq_iff, exists_eq_left, hc, ite_mul, one_mul, zero_mul]
  · obtain ⟨u, rfl⟩ := z_identity_cat_ite_eq_left hz
    obtain ⟨u', rfl, rfl⟩ := (hkeyImpl x u).1 hx
    rw [matrix_eq_range_cat_ite_eq_left, matrix_eq_range_cat_ite_eq_left]
    exact hw u'

theorem aeval_eq_c (e : N'.U → N.U) (hs : Function.Surjective e) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) : N'.val φ o w' = N.val φ o w := by
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  have hinv := Function.surjInv_eq hs
  refine le_antisymm (valuation_le_mul_cat_ite_eq_left φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0 fun u => (hw u).le)
    (valuation_le_mul_cat_ite_eq_left φ o (Function.surjInv hs) (fun u => by rw [← hc, hinv]) (fun u u' v h => ?_)
      (fun u _ => ⟨e u, he (hinv _)⟩) (h0.elim fun u hu => ⟨e u, hc u ▸ hu⟩) fun u => by rw [hw, hinv])
  simpa only [hinv] using (hl _ _ v).2 h

theorem injective_inj_eq (e : N'.U → N.U) (hs : ∀ u ∉ Set.range e, N.c u = 0) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) : N'.val φ o w' = N.val φ o w := by
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  let N₀ : InjInjectiveCatData V := ⟨N'.U, N.X, N'.c, fun u => N.l (e u), N.inj.comp he⟩
  have hTendstoEqBy : N₀.evalEqSum = N.evalEqSum := funext fun z =>
    Fintype.sum_of_injective e he _ _ (fun u hu => by rw [hs u hu, ite_self]) fun u => by rw [hc]
  exact (aeval_eq_c (N := N₀) (N' := N') φ o (fun u => u) Function.surjective_id (fun _ => rfl) hl h0 hw).trans
    (congrArg (φ.sSupGNonnegSSup · _) hTendstoEqBy)

section cat
variable {M : Type} [Fintype M] [DecidableEq M] (N) (b : N.X → Bool) {o} {S : Finset V} (ho : o ∈ S) (m₀ : M)

include ho in
theorem injective_gt_cat_ite_eq_left : Function.Injective fun (p : {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}) (v : V) =>
    (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀) := fun p q h => by
  refine Subtype.ext (Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v))) ?_)
  simpa [ho] using congrArg Prod.snd (congrFun h o)

def cat : InjInjectiveCatData V where
  U := {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}
  X := N.X × M
  c p := N.c p.1.1
  l p v := (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀)
  inj := N.injective_gt_cat_ite_eq_left b ho m₀

variable {N b} (hb : ∀ u v, b (N.l u v) = b (N.l u o))

private theorem cat_identity_cat_ite_eq_left (p : (N.cat b ho m₀).U) :
    finrankBoundIffToSubring (fun _ => b) o S m₀ N.evalEqSum ((N.cat b ho m₀).l p) = N.c p.1.1 := by
  obtain ⟨⟨u, m⟩, hp⟩ := p
  change N.evalEqSum (N.l u) * (if b (N.l u o) then equalityTensor S fun v => if v ∈ S then m else m₀
    else if ∀ v, (if v ∈ S then m else m₀) = m₀ then 1 else 0) = N.c u
  rw [sum_eq_single_ite_eq_right_eq]
  split_ifs with h1 h2
  · rw [equalityTensor, ite_eq_left fun u hu v hvImpl => by simp [hu, hvImpl], mul_one]
  · exact mul_one _
  · obtain rfl : m = m₀ := hp.resolve_left h1
    simp at h2

include hb in
private theorem cat_identity (x : V → N.X × M) (hx : ∀ v, v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).evalEqSum x = finrankBoundIffToSubring (fun _ => b) o S m₀ N.evalEqSum x := by
  by_cases h : ∃ p, x = (N.cat b ho m₀).l p
  · obtain ⟨p, rfl⟩ := h
    rw [cat_identity_cat_ite_eq_left, sum_eq_single_ite_eq_right_eq]
    rfl
  have h1 : (N.cat b ho m₀).evalEqSum x = 0 := by_contra fun h' => h (z_identity_cat_ite_eq_left h')
  refine h1.trans (Eq.symm (by_contra fun hNeInProof => h ?_))
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 hNeInProof
  obtain ⟨u, hu⟩ := z_identity_cat_ite_eq_left h2
  have hu' (v : V) : (x v).1 = N.l u v := congrFun hu v
  by_cases hm : b (x o).1
  · rw [ite_eq_left hm] at h3
    refine ⟨⟨(u, (x o).2), .inl (hu' o ▸ hm)⟩, funext fun v => Prod.ext (hu' v) ?_⟩
    change _ = if v ∈ S then (x o).2 else m₀
    split_ifs with hvImpl
    · exact ite_ne_right_iff_finrank_bound_iff_to_subring h3 v hvImpl o ho
    · exact hx v hvImpl (by rw [hu', hb, ← hu', hm])
  · rw [ite_eq_right hm] at h3
    exact ⟨⟨(u, m₀), .inr rfl⟩, funext fun v => Prod.ext (hu' v) ((ite_ne_right_iff_finrank_bound_iff_to_subring h3 v).trans (ite_self _).symm)⟩

include hb in
theorem cat_eq_log (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a + if b a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have hb' (x : V → N.X) (hx : N.evalEqSum x ≠ 0) (v : V) : b (x v) = b (x o) := by
    obtain ⟨u, rfl⟩ := z_identity_cat_ite_eq_left hx
    exact hb u v
  have h1 := log_identity_padic_tensor_valuations (b := fun _ => b) (o := o) (S := S) (m₀ := m₀) φ (value_ne_zero_s_inf_integral h0) hb'
    fun v a => if v = o then w a else 0
  refine Eq.trans (le_antisymm ?_ ?_) (h1.trans ?_)
  · obtain ⟨u, hu⟩ := h0
    refine s_sup_bound_cat_ite_eq_left φ (fun _ a => a) (fun v (a : N.X × M) => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => cat_identity ho m₀ hb x hx) (fun x hx => by_contra fun hNeInProof => hx ?_)
      (value_ne_zero_s_inf_integral ⟨⟨(u, m₀), .inr rfl⟩, hu⟩) fun _ _ => le_rfl
    obtain ⟨p, rfl⟩ := z_identity_cat_ite_eq_left hNeInProof
    exact fun v hvImpl _ => ite_eq_right hvImpl
  · refine φ.s_sup_bound_to_tensor_valuation (fun v a => (a.1, if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
      (value_ne_zero_finrank_bound_iff_to_subring (value_ne_zero_s_inf_integral h0)) fun _ _ => le_rfl
    rw [cat_identity ho m₀ hb _ fun v hvImpl hm => ite_eq_left ⟨hvImpl, hm⟩]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hNeInProof => ?_)
    have h2 := hb' _ hNeInProof
    by_cases hm : b (x o).1
    · rw [ite_eq_left hm, ite_eq_left hm]
      exact hq_eq (forall₂_congr fun u hu => forall₂_congr fun v hvImpl => by simp [hu, hvImpl])
    · rw [ite_eq_right hm, ite_eq_right hm]
      exact hq_eq (forall_congr' fun v => by simp [h2 v, hm])
  · congr 1
    funext v a
    by_cases hvImpl : v = o <;> simp [hvImpl]

end cat
end InjInjectiveCatData
end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
