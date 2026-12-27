-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.AlgebraMapIdentity
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
open Flat (vleft)
variable {E : Finset ℝ}

structure CoeffCondition (E : Finset ℝ) (n : ℕ) (e : Fin (n + 1) → ℝ) : Prop where
  mono : StrictMono e
  zero : e 0 = 0
  image : (univ.image fun α : Fin n => e α.succ) = E

theorem strict_mono_eq_univ (hE : ∀ a ∈ E, 0 < a) : ∃ n e, CoeffCondition E n e := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2 ⟨fun _ => hE _ (by simp), ?_⟩, rfl, ?_⟩
  · exact (E.orderEmbOfFin rfl).strictMono
  · simp

namespace CoeffCondition
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : CoeffCondition E n e)
include h

theorem submatrix_identity_restrict {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by simpa [← h.image] using ha

theorem value_nonneg_labelled_tensor (k : Fin (n + 1)) : 0 ≤ e k := h.zero ▸ h.mono.monotone (Fin.zero_le k)

theorem a_identity (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.submatrix_identity_restrict ha
  exact h.zero ▸ h.mono (Fin.succ_pos α)

theorem a_le_last (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.submatrix_identity_restrict ha
  exact h.mono.monotone (Fin.le_last _)

theorem inl_succ_mem (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  cases k using Fin.cases with
  | zero => exact .inl h.zero
  | succ α => exact .inr (h.image ▸ mem_image_of_mem _ (mem_univ α))

theorem range_identity_subset_convex_hull_last : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  have h1 := Fin.sum_univ_succ e
  have h2 := Fin.sum_univ_castSucc e
  rw [sum_sub_distrib]
  linarith [h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc fun k => e k * l k.succ, h.zero, Fin.succ_last, hl]
  simp only [zero_mul, mul_zero, zero_add, add_zero, Fin.succ_castSucc]

end CoeffCondition

open Classical in
def rootIffSubsetConvexHullLast (E : Finset ℝ) (y : ℝ) : Finset (MoveCarrier E) := {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem inl_mem_root_iff {y : ℝ} (b : Bool) : .inl b ∈ rootIffSubsetConvexHullLast E y := by simp [rootIffSubsetConvexHullLast]

theorem inr_iff_subset_convex_hull_last {y : ℝ} {a : E} : .inr a ∈ rootIffSubsetConvexHullLast E y ↔ (a : ℝ) ≤ y := by
  simp only [rootIffSubsetConvexHullLast, mem_filter, mem_univ, true_and, Sum.inr.injEq, forall_eq']

theorem top_identity_eq_root_iff (hE : ∀ a ∈ E, 0 < a) : topIdentity E = rootIffSubsetConvexHullLast E 0 := by
  ext (b | a)
  · cases b <;> simp [topIdentity, inl_mem_root_iff]
  · simp [topIdentity, inr_iff_subset_convex_hull_last, hE a a.2]

theorem univ_eq_root_iff {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = rootIffSubsetConvexHullLast E y := by
  ext (b | a)
  · simp [inl_mem_root_iff]
  · simp [inr_iff_subset_convex_hull_last, hy a a.2]

theorem value_nonneg_subset_convex_hull_last (j : ℕ) : 0 ≤ derivMemW j := Real.sqrt_nonneg _

private theorem segment_membership {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : EuclideanPlane) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have h0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, sub_nonneg.2 ((div_le_one h0).2 hy), by positivity, by ring, ?_⟩
  ext i
  fin_cases i
  · simp
    field_simp
  · simp

private theorem dist_identity_separation_quotient_metric_space (a b c d : ℝ) : dist (!₂[a, b] : EuclideanPlane) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq]

private theorem fin_cases_eq_subset_convex_hull_last : (0 : EuclideanPlane) = !₂[0, 0] := by
  ext i
  fin_cases i <;> rfl

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem vleft_eq_pow_subset_convex_hull_last (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    vleft (fun v : rootIffSubsetConvexHullLast E y => inlInrLocal E j L v) = (L + y * derivMemW j + √(L ^ 2 + (y * derivMemW j) ^ 2)) / 2 := by
  have hy0 : 0 ≤ y * derivMemW j := mul_nonneg (hy.elim ge_of_eq fun h => (hE y h).le) (value_nonneg_subset_convex_hull_last j)
  have h1 : vleft (fun v : rootIffSubsetConvexHullLast E y => inlInrLocal E j L v) = vleft ![0, !₂[0, L], !₂[y * derivMemW j, 0]] := by
    refine le_antisymm (vleft_bound _ _ ?_) (vleft_bound _ _ fun v => subset_convexHull _ _ ?_)
    · rintro ⟨(_ | _) | a, hvImpl⟩
      · exact subset_convexHull _ _ ⟨0, rfl⟩
      · exact subset_convexHull _ _ ⟨1, rfl⟩
      · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 2)
          (segment_membership (hE a a.2) (inr_iff_subset_convex_hull_last.1 hvImpl) _)
    · fin_cases v
      · exact ⟨⟨_, inl_mem_root_iff false⟩, rfl⟩
      · exact ⟨⟨_, inl_mem_root_iff true⟩, rfl⟩
      · rcases hy with rfl | hy
        · exact ⟨⟨_, inl_mem_root_iff false⟩, by simpa [inlInrLocal] using fin_cases_eq_subset_convex_hull_last⟩
        · exact ⟨⟨.inr ⟨y, hy⟩, inr_iff_subset_convex_hull_last.2 le_rfl⟩, rfl⟩
  rw [h1, vleft_eq_dist_exists_flat, fin_cases_eq_subset_convex_hull_last, dist_identity_separation_quotient_metric_space, dist_identity_separation_quotient_metric_space, dist_identity_separation_quotient_metric_space]
  simp only [sub_self, zero_sub, sub_zero, even_two, Even.neg_pow, zero_pow two_ne_zero, zero_add, add_zero]
  rw [Real.sqrt_sq hL, Real.sqrt_sq hy0, add_comm (_ ^ 2)]
  ring

theorem vleft_le_mul (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    vleft (fun v : algebraMapIdentity E => inlInrLocal E j L v) ≤ y * derivMemW j := by
  refine (vleft_bound _ ![0, !₂[y * derivMemW j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, hvImpl⟩
    · exact subset_convexHull _ _ ⟨0, rfl⟩
    · simp [algebraMapIdentity] at hvImpl
    · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1)
        (segment_membership (hE a a.2) (hy a a.2) _)
  · rw [vleft_eq_dist, fin_cases_eq_subset_convex_hull_last, dist_identity_separation_quotient_metric_space]
    simpa using Real.sqrt_sq (mul_nonneg hy0 (value_nonneg_subset_convex_hull_last j))

omit hE

def InlVleftCondition (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (MoveCarrier E), .inl false ∈ S → φ.g S = vleft fun v : S => inlInrLocal E j L v

namespace InlVleftCondition
variable {j} {φ : GNonnegMonoGNonnegData (MoveCarrier E)} (h : InlVleftCondition φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ} (he : CoeffCondition E n e) (hL : 0 < L)
include h he hL

theorem add_le_root_iff (k : Fin (n + 1)) : L + e k * derivMemW j / 2 ≤ φ.g (rootIffSubsetConvexHullLast E (e k)) ∧
    φ.g (rootIffSubsetConvexHullLast E (e k)) ≤ L + e k * derivMemW j / 2 + (e (Fin.last n) * derivMemW j) ^ 2 / (4 * L) := by
  rw [h _ (inl_mem_root_iff _), vleft_eq_pow_subset_convex_hull_last he.a_identity j hL.le (he.inl_succ_mem k)]
  have h1 : L ≤ √(L ^ 2 + (e k * derivMemW j) ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (e k * derivMemW j)])
  have h2 := (pow_bound_in_proof_exists_flat (x := e k * derivMemW j) hL).2
  have h3 : (e k * derivMemW j) ^ 2 / (2 * L) ≤ (e (Fin.last n) * derivMemW j) ^ 2 / (2 * L) := by
    have := he.value_nonneg_labelled_tensor k
    have := value_nonneg_subset_convex_hull_last j
    have := he.mono.monotone (Fin.le_last k)
    gcongr
  have h4 : (e (Fin.last n) * derivMemW j) ^ 2 / (2 * L) = 2 * ((e (Fin.last n) * derivMemW j) ^ 2 / (4 * L)) := by
    field_simp
    ring
  constructor <;> linarith

theorem top_identity_eq_root_iff : φ.g (topIdentity E) = L := by
  rw [ArbitraryCatTheory.top_identity_eq_root_iff he.a_identity, h _ (inl_mem_root_iff _), vleft_eq_pow_subset_convex_hull_last he.a_identity j hL.le (.inl rfl)]
  simp [Real.sqrt_sq hL.le]

theorem univ_le_last : φ.g univ ≤ L + e (Fin.last n) * derivMemW j := by
  rw [univ_eq_root_iff he.a_le_last, h _ (inl_mem_root_iff _), vleft_eq_pow_subset_convex_hull_last he.a_identity j hL.le (he.inl_succ_mem _)]
  have h0 := mul_nonneg (he.value_nonneg_labelled_tensor (Fin.last n)) (value_nonneg_subset_convex_hull_last j)
  have : √(L ^ 2 + (e (Fin.last n) * derivMemW j) ^ 2) ≤ L + e (Fin.last n) * derivMemW j :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  linarith

omit hL in
theorem last_bound : φ.g (algebraMapIdentity E) ≤ e (Fin.last n) * derivMemW j :=
  (h _ inl_membership_algebra_map_identity).trans_le (vleft_le_mul he.a_identity j (he.value_nonneg_labelled_tensor _) he.a_le_last)

end InlVleftCondition
end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
