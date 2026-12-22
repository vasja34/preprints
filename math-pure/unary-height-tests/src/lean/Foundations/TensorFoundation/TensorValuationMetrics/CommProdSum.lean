-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.ValuationSubringCondition
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.Real.Cardinality
public import TensorFoundation.TensorValuationMetrics.Push

@[expose] public section
namespace ValuationSubringInProof
open Finset MulUnusedSectionVarsTheory Filter Topology


noncomputable section
variable {K V J X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J] [DecidableEq J]
  [Fintype X] [Fintype Y] {φ : DerivationConstLinOrdCases K V → ℝ}
instance : Inhabited (V ⊕ J) := ⟨.inl default⟩
def cjImpl (f : J → X → K) (T : (V ⊕ J → X) → K) (x : V → X) : K := ∑ t : J → X, (∏ j, f j (t j)) * T (Sum.elim x t)
def natDegreeEqQ (J : Type) (T : (V → X) → K) (z : V ⊕ J → X) : K := T fun v => z (.inl v)
lemma exists_inr_inl {S : (V ⊕ J → X) → K} {T : (V ⊕ J → Y) → K} (h : MeasureSubgroupEquivCondition S T) (f) : ∃ f', MeasureSubgroupEquivCondition (cjImpl f S) (cjImpl f' T) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun j s => ∑ t, f j t * A (.inr j) t s, fun v => A (.inl v), fun x => ?_⟩
  simp only [cjImpl, hA, Fintype.prod_sum, mul_sum, sum_mul]
  rw [sum_comm, ← (Equiv.sumArrowEquivProdArrow V J Y).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [Fintype.prod_sum_type, prod_mul_distrib]
  show _ * ((∏ v, A _ (x v) (y v)) * (∏ j, A _ (t j) (s j)) * T (Sum.elim y s)) = _
  ring
lemma elim_gt_comm_prod_sum (f : J → X × Y → K) (S : (V ⊕ J → X) → K) (T : (V ⊕ J → Y) → K) (x) : cjImpl f (kroneckerMapEqTrace S T) x =
    ∑ s : J → X, ∑ t : J → Y, (∏ j, f j (s j, t j)) * (S (Sum.elim (fun v => (x v).1) s) *
      T (Sum.elim (fun v => (x v).2) t)) := by
  rw [cjImpl, ← (Equiv.arrowProdEquivProdArrow J (fun _ => X) (fun _ => Y)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  simp only [kroneckerMapEqTrace]; congr 3 <;> ext (_ | _) <;> rfl
lemma sum_identity_comm_prod_sum (f : J → X × Y → K) (S : (V → X) → K) (T : (V ⊕ J → Y) → K) :
    cjImpl f (kroneckerMapEqTrace (natDegreeEqQ J S) T) = kroneckerMapEqTrace S (cjImpl (fun j t => ∑ s, f j (s, t)) T) := funext fun x => by
  rw [elim_gt_comm_prod_sum, sum_comm]
  simp only [kroneckerMapEqTrace, cjImpl, Fintype.prod_sum, mul_sum, sum_mul]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => mul_left_comm ..

variable {Z : Type} {D : Z → Z → ℝ} (h : Spec K Z D)
include h
lemma uniform_points_comm_prod_sum {γ : ℝ → Z} {l : ℝ} (analyticAtInProof : 0 < l)
    (g : ∀ s ∈ Set.Icc (-1:ℝ) 2, ∀ t ∈ Set.Icc (-1:ℝ) 2, D (γ s) (γ t) = |s - t| * l) (z) :
    2 * D (γ 0) z ^ 2 + 2 * l ^ 2 ≤ D (γ 1) z ^ 2 + D (γ (-1)) z ^ 2 := by
  have I := spec_in_proof_spec K
  obtain ⟨N, n, n0, n1⟩ := M.LocMeasureCondition.flat I (L := fun s => l⁻¹ * D (γ s) z)
    ⟨Z, _, z, γ, I.scale h _ (inv_pos.2 analyticAtInProof), fun s a t b => by simp only [g s a t b]; field_simp, fun _ => rfl⟩
  have nn : ∀ u, 0 ≤ N u := fun u => by simpa using I.nonnegative_in_proof n.1 u 0
  have := (eval_eq_sum_valuation_subring_condition n (0, -1) (1, 0)).ge.trans (add_le_add
    (pow_le_pow_left₀ (nn _) (by simpa using n1 1 (by norm_num)) 2)
    (pow_le_pow_left₀ (nn _) (by simpa using n1 (-1) (by norm_num)) 2))
  rw [n0, n.2.2] at this; field_simp at this; linarith
lemma pow_bound_in_proof_comm_prod_sum (x y v u) : D x v ^ 2 + D y u ^ 2 ≤ D x y ^ 2 + D v y ^ 2 + D v u ^ 2 + D x u ^ 2 := by
  have I := spec_in_proof_spec K
  obtain ⟨Z, E, i, m, hZImpl, hi, m1, prodEqMul, -⟩ := I.sat h
  have hm : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ r' ∈ Set.Icc (0:ℝ) 1, E (m x v r) (m x v r') = |r - r'| * D x v :=
    fun r hr r' hr' => by
      refine le_antisymm (prodEqMul x v r hr r' hr') ?_
      have a1 := (m1 x v r hr).1; have a2 := (m1 x v r' hr').1
      rw [hi] at a1 a2
      rw [← abs_of_nonneg (I.nonnegative_in_proof h x v), ← abs_mul, abs_le]
      constructor <;> linarith [I.triImpl hZImpl (i x) (m x v r) (m x v r'), I.triImpl hZImpl (i x) (m x v r') (m x v r),
        I.comm hZImpl (m x v r) (m x v r')]
  have k : ∀ z, 2 * E (m x v (1 / 2)) (i z) ^ 2 + D x v ^ 2 / 2 ≤ D x z ^ 2 + D v z ^ 2 := fun z => by
    have a1 : E (m x v 0) (i z) ≤ D x z := by
      linarith [I.triImpl hZImpl (m x v 0) (i x) (i z), I.comm hZImpl (m x v 0) (i x), (m1 x v 0 (by simp)).1, hi x z]
    have a2 : E (m x v 1) (i z) ≤ D v z := by
      linarith [I.triImpl hZImpl (m x v 1) (i v) (i z), (m1 x v 1 (by simp)).2, hi v z]
    have a1 := pow_le_pow_left₀ (I.nonnegative_in_proof hZImpl ..) a1 2; have a2 := pow_le_pow_left₀ (I.nonnegative_in_proof hZImpl ..) a2 2
    rcases (I.nonnegative_in_proof h x v).eq_or_lt with analyticAtInProof | analyticAtInProof
    · have b := fun r hr => pow_le_pow_left₀ (I.nonnegative_in_proof hZImpl ..) ((I.triImpl hZImpl (m x v (1 / 2)) (m x v r) (i z)).trans_eq
        (by rw [hm _ (by norm_num) r hr, ← analyticAtInProof, mul_zero, zero_add])) 2
      rw [← analyticAtInProof]; linarith [b 0 (by simp), b 1 (by simp)]
    have b := fun (c σ : ℝ) (e : |σ| = 1 / 4) (H : ∀ s ∈ Set.Icc (-1:ℝ) 2, c + s * σ ∈ Set.Icc (0:ℝ) 1) =>
      uniform_points_comm_prod_sum hZImpl (γ := fun s => m x v (c + s * σ)) (l := D x v / 4) (by positivity) (fun s a t b => by
        rw [hm _ (H s a) _ (H t b), add_sub_add_left_eq_sub, ← sub_mul, abs_mul, e]; ring) (i z)
    have b1_impl := b (1 / 4) (1 / 4) (by norm_num) fun s a => ⟨by linarith [a.1], by linarith [a.2]⟩
    have b2_impl := b (1 / 2) (1 / 4) (by norm_num) fun s a => ⟨by linarith [a.1], by linarith [a.2]⟩
    have b3_impl := b (3 / 4) (-(1 / 4)) (by norm_num) fun s a => ⟨by linarith [a.2], by linarith [a.1]⟩
    norm_num at b1_impl b2_impl b3_impl ⊢; linarith
  have := pow_le_pow_left₀ (I.nonnegative_in_proof hZImpl ..) (I.triImpl hZImpl (i y) (m x v (1 / 2)) (i u)) 2
  rw [hi, I.comm hZImpl (i y)] at this
  linarith [k y, k u, sq_nonneg (E (m x v (1 / 2)) (i y) - E (m x v (1 / 2)) (i u))]
omit h

variable {L P Q Θ : Type} [Fintype L] [DecidableEq L] [Fintype P] [DecidableEq P] [Fintype Q] [Fintype Θ]

end
end ValuationSubringInProof
