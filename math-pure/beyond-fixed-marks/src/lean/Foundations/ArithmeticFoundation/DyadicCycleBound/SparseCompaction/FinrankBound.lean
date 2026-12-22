-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.Shift
import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.ScalarColumnImage
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
namespace CompColTheory

lemma card_bound_finrank_bound (P D : Type) [Fintype P] [Fintype D] [Nonempty D] :
    ∃ col : P → D, ∀ d, card D * #{p | col p = d} ≤ card P + card D := by
  have h0 : 0 < card D := Fintype.card_pos
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := P) (β := D × Fin (card P / card D + 1))
    (by simpa using (Nat.lt_mul_div_succ _ h0).le)
  refine ⟨fun p => (e p).1, fun d => ?_⟩
  have h : #{p | (e p).1 = d} ≤ card P / card D + 1 := by
    refine (card_le_card_of_injOn (t := univ) (fun p => (e p).2) (fun _ _ => mem_univ _)
      fun p hp q hq r => e.injective (Prod.ext ?_ r)).trans (by simp)
    exact (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
  have := Nat.mul_div_le (card P) (card D)
  exact (Nat.mul_le_mul_left _ h).trans (by rw [mul_add]; omega)

def finrank_bound_sparse_compaction (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => a * 2 ^ l + 1

lemma monotone_finrank_bound (a : ℕ) : Monotone (finrank_bound_sparse_compaction a) := monotone_nat_of_le_succ fun l => by
  cases l with
  | zero => exact Nat.zero_le _
  | succ l => simp only [finrank_bound_sparse_compaction, pow_succ]; nlinarith [Nat.zero_le (a * 2 ^ l)]

lemma add_le_pow_finrank_bound {a n l : ℕ} (h : finrank_bound_sparse_compaction a l ≤ n) : a * 2 ^ l ≤ 2 * n + a := by
  cases l with
  | zero => omega
  | succ l => rw [pow_succ, ← mul_assoc]; simp only [finrank_bound_sparse_compaction] at h; omega

lemma gen_eq_algebra_map (a j n : ℕ) : ∃ l : Fin (j + 1), n ≤ 2 ^ j * a →
    ∀ m : Fin (j + 1), finrank_bound_sparse_compaction a m ≤ n ∧ n < finrank_bound_sparse_compaction a (m + 1) ↔ l = m := by
  by_cases h : n ≤ 2 ^ j * a
  swap; · exact ⟨0, (absurd · h)⟩
  have hj : n < finrank_bound_sparse_compaction a (j + 1) := by rw [finrank_bound_sparse_compaction, mul_comm]; omega
  have ex : ∃ l, n < finrank_bound_sparse_compaction a (l + 1) := ⟨j, hj⟩
  have h1 := Nat.find_spec ex
  have h2 : finrank_bound_sparse_compaction a (Nat.find ex) ≤ n := by
    rcases e : Nat.find ex with _ | l
    exacts [Nat.zero_le _, not_lt.1 (Nat.find_min ex (by omega))]
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex hj)⟩, fun _ m => ⟨fun k => Fin.ext ?_, ?_⟩⟩
  · have := (monotone_finrank_bound a).reflect_lt (k.1.trans_lt h1)
    have := Nat.find_min' ex k.2
    simp only; omega
  · rintro rfl; exact ⟨h2, h1⟩

variable [Val]

lemma submodule_gt_finrank_bound {ι J : Type} [Fintype J] {s s' w n : ℕ} {Φ Ψ : (ι → F) → SubmoduleAddMonoidAlgebraFrame} (r : J → ι) (h : HasSubmoduleBound s Φ) (h' : HasSubmoduleBound s' Ψ)
    (hJImpl : card J < 2 ^ w) (hn : n < 2 ^ w) :
    HasSubmoduleBound (10 * s + 10 * s' + 2000 * (card J + w + 1)) fun x => if wt (fun j => x (r j)) < n then Φ x else Ψ x := by
  have v : ∀ t, CompCondition fun x : ι ⊕ Option (Fin w) → F => x (.inr t) := fun t => CompCondition.exists_arithmetic_abelian_heights _
  have hw : ∀ x : ι → F, normedFieldEqNorm (valuationLeOne w (wt fun j => x (r j))) = wt fun j => x (r j) := fun x =>
    k_identity ((card_le_univ _).trans_lt hJImpl)
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_card ((submodule_gt_host (submodule_gt_star_cast_gt_condition_mono (fun j => CompCondition.exists_arithmetic_abelian_heights (.inl (r j))) fun i => v (some i))
    (submoduleSubmoduleGtSlotsIdle.submodule_gt_const w (fun i => v (some i)) (fun i => CompCondition.const (valuationLeOne w n i)) (CompCondition.const 0) (v none))).mul
    (submodule_identity_sum_fin_eq_sum_range_extend_injective (v none) (submodule_gt_ring h .inl) (submodule_gt_ring h' .inl)))) (by simp; omega)) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, k_identity hn]
  have e : ∀ u : Option (Fin w) → F, ((normedFieldEqNorm fun i => u (some i)) = wt (fun j => x (r j)) ∧
      (u none = 1 ↔ (normedFieldEqNorm fun i => u (some i)) < n)) ↔
      u = fun t => t.elim (adjoinEqTop (wt (fun j => x (r j)) < n)) (valuationLeOne w (wt fun j => x (r j))) := fun u => by
    refine ⟨fun ⟨a, b⟩ => funext ?_, ?_⟩
    · rintro (_ | i)
      exacts [iff_a_identity.2 (a ▸ b), congrFun (a_identity_sum_fin_eq_sum_range_extend_injective a) i]
    · rintro rfl
      exact ⟨hw x, p_iff.trans (iff_of_eq (congrArg (· < n) (hw x).symm))⟩
  simp only [e, sum_identity_bool, Option.elim_none, p_iff]

theorem card_bound : ∃ c, 0 < c ∧ ∀ (J Kv D : Type) [Fintype J] [Fintype Kv] [Fintype D] [Nonempty D] (j a k : ℕ),
    card J ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → card D ≤ a →
    ∃ (P : Type) (_ : Fintype P) (ν : (J → F) → J → P) (col : P → D), card P ≤ c * (j + 1) * (2 ^ j * a) ∧
      ValuationConditionInjOnCondition (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv (fun _ => True) ν ∧
      ∀ S d, card D * #{i | S i = 1 ∧ col (ν S i) = d} ≤ c * (j + 1) * (2 * wt S + a) := by
  obtain ⟨c, hc⟩ := is_integral_to_subring
  refine ⟨210 * c + 88000, by omega, fun J Kv D _ _ _ _ j a k hJImpl hk hD => ?_⟩
  have a0 : 0 < a := Fintype.card_pos.trans_le hD
  have split : ∀ l : Fin (j + 1), 2 ^ (j - l) * (a * 2 ^ (l : ℕ)) = 2 ^ j * a := fun l => by
    rw [mul_comm a, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ l.2)]
  have small : ∀ l : Fin (j + 1), a * 2 ^ (l : ℕ) ≤ 2 ^ j * a := fun l =>
    split l ▸ Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  choose P _ ν hP inj inlGt using fun l : Fin (j + 1) =>
    hc J Kv (j - l) (a * 2 ^ (l : ℕ)) k (split l ▸ hJImpl) ((small l).trans hk)
  replace hP : ∀ l, card (P l) ≤ c * (j + 1) * (a * 2 ^ (l : ℕ)) := fun l => (hP l).trans (by gcongr; omega)
  choose col hcol using fun l => card_bound_finrank_bound (P l) D
  choose sc hscImpl using gen_eq_algebra_map a j
  have hw : ∀ S : J → F, wt S ≤ 2 ^ j * a := fun S => (card_le_univ _).trans hJImpl
  have subInProof : ∀ S : J → F, finrank_bound_sparse_compaction a (sc (wt S)) ≤ wt S ∧ wt S ≤ a * 2 ^ (sc (wt S) : ℕ) := fun S =>
    ((hscImpl _ (hw S) _).2 rfl).imp_right Nat.le_of_lt_succ
  refine ⟨Σ l, P l, inferInstance, fun S i => ⟨sc (wt S), ν _ S i⟩, fun p => col _ p.2, ?_,
    ⟨fun S _ i hi i' hi' e => inj _ S (subInProof S).2 hi hi' (by simpa using e), ?_⟩, fun S d => ?_⟩
  · rw [Fintype.card_sigma]
    refine (sum_le_sum fun l _ => hP l).trans ?_
    rw [← mul_sum, ← mul_sum, Fin.sum_univ_eq_sum_range (2 ^ ·), Nat.geomSum_eq le_rfl]
    calc c * (j + 1) * (a * ((2 ^ (j + 1) - 1) / (2 - 1))) ≤ c * (j + 1) * (a * (2 ^ j * 2)) := by gcongr; omega
      _ = 2 * c * (j + 1) * (2 ^ j * a) := by ring
      _ ≤ _ := by gcongr; omega
  swap
  · have h1 : #{i | S i = 1 ∧ col _ (ν (sc (wt S)) S i) = d} ≤ #{p | col (sc (wt S)) p = d} :=
      card_le_card_of_injOn (ν _ S) (fun i hi => by simpa using (mem_filter.1 hi).2.2)
        fun i hi i' hi' e => inj _ S (subInProof S).2 (mem_filter.1 hi).2.1 (mem_filter.1 hi').2.1 e
    refine (Nat.mul_le_mul_left _ h1).trans ((hcol _ d).trans ?_)
    have h2 := (hP _).trans (Nat.mul_le_mul_left _ (add_le_pow_finrank_bound (subInProof S).1))
    have h3 : a ≤ (j + 1) * (2 * wt S + a) := by nlinarith
    nlinarith [Nat.zero_le (c * ((j + 1) * (2 * wt S + a)))]
  obtain ⟨M, hM⟩ : ∃ M, M = (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := ⟨_, rfl⟩
  have inlInrFinrankBound : 0 < 2 ^ j * a := by positivity
  have countableMvPolynomial : c * M = c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by rw [hM]; ring
  have zero : ∀ l, HasSubmoduleBound (c * M) fun x : J ⊕ (J ⊕ Σ l, P l) × Kv → F =>
      adjoinEqTop (∀ (p : P l) k, x (.inr (.inr ⟨l, p⟩, k)) = 0) := fun l =>
    submodule_in_proof_arg_comp (submodule_gt fun p : P l => submodule_gt fun k : Kv =>
      have v := CompCondition.exists_arithmetic_abelian_heights (ι := J ⊕ (J ⊕ Σ l, P l) × Kv) (.inr (.inr ⟨l, p⟩, k))
      submodule_gt_arg_comp v v v fun u _ _ => u = 0)
      (countableMvPolynomial ▸ Nat.mul_le_mul ((hP l).trans (Nat.mul_le_mul_left _ (small l))) (by omega))
  have fill := fun l : Fin (j + 1) => submodule_in_proof_arg_comp (s' := c * M) (submodule_gt_ring (κ := J ⊕ (J ⊕ Σ l, P l) × Kv) (inlGt l)
    (Sum.map id (Prod.map (Sum.map id (Sigma.mk l)) id))) (by rw [split, countableMvPolynomial]; gcongr <;> omega)
  have hk' : 2 ^ j * a + 1 < 2 ^ (k + 2) := by have := Nat.two_pow_pos k; rw [pow_add]; omega
  have ht : ∀ l : Fin (j + 1), finrank_bound_sparse_compaction a (l + 1) < 2 ^ (k + 2) := fun l => by have := small l; rw [finrank_bound_sparse_compaction]; omega
  have hcnt : card J + (k + 2) + 1 ≤ 4 * M := by
    have h1 : 2 ^ j * a * (k + 1) ≤ M := by
      rw [hM]; exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ j.succ_pos) (by omega)
    nlinarith [Nat.zero_le (2 ^ j * a * k), Nat.le_mul_of_pos_left k inlInrFinrankBound]
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_gt_prod fun l : Fin (j + 1) => submodule_gt_finrank_bound Sum.inl (submodule_gt_finrank_bound Sum.inl (zero l) (fill l)
    (w := k + 2) (by omega) ((monotone_finrank_bound a (Nat.le_succ _)).trans_lt (ht l))) (zero l) (by omega) (ht l)) ?_) fun x => ?_
  · rw [Fintype.card_fin]
    refine (Nat.mul_le_mul_left _ (show _ ≤ (210 * c + 88000) * M by linarith)).trans (le_of_eq ?_)
    rw [hM]; ring
  simp only [Sum.map_inl, Sum.map_inr, Prod.map_apply, id, true_and, Sigma.forall, submodule_eq_prod (J := Fin (j + 1))]
  generalize hS : (fun j => x (.inl j)) = S
  simp only [congrFun hS]
  refine prod_congr rfl fun l _ => ?_
  by_cases hl : sc (wt S) = l
  · subst hl
    have h1 : wt S < finrank_bound_sparse_compaction a (sc (wt S) + 1) := Nat.lt_succ_of_le (subInProof S).2
    simp [existsMatrixFull, (subInProof S).2, h1, (subInProof S).1.not_gt]
  · have e : ∀ v (p : P l), existsMatrixFull S (fun i => (⟨sc (wt S), ν _ S i⟩ : Σ l, P l)) v ⟨l, p⟩ = 0 := fun v p =>
      value_eq_zero_shift fun i _ e => hl (congrArg Sigma.fst e)
    simp only [e]
    split_ifs with h1 h2
    exacts [rfl, absurd ((hscImpl _ (hw S) l).1 ⟨not_lt.1 h2, h1⟩) hl, rfl]

end CompColTheory
end
end ArithmeticProofFramework.DyadicCycleBound
