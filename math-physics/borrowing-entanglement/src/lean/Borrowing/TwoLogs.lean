module

public import Borrowing.Oscillation
public import Borrowing.Defect
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

@[expose] public section

/-! Two vanishing translations yield arbitrarily small positive vanishing translations. -/
noncomputable section
namespace Borrowing
open Real Set Filter Topology

theorem logarithm_independence (a b : ℕ) (hb : b ≠ 0) : (b:ℝ)*log 2 ≠ a*log 3 := by
  intro h
  rw [← log_pow,← log_pow] at h
  have he : (2:ℝ)^b = (3:ℝ)^a :=
    log_injOn_pos (show 0 < (2:ℝ)^b by positivity) (show 0 < (3:ℝ)^a by positivity) h
  have ht : (2:ℕ)^b = (3:ℕ)^a := by exact_mod_cast he
  have hh := (show Even (2:ℕ) by decide).pow_of_ne_zero hb
  rw [ht] at hh
  exact (Nat.not_even_iff_odd.mpr ((show Odd (3:ℕ) by decide).pow)) hh

theorem real_generator {u x : ℝ} (hx : 0 < x) (h : x ∈ AddSubgroup.zmultiples u) :
    ∃ a : ℕ, a ≠ 0 ∧ (a:ℝ)*|u| = x := by
  obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  rw [zsmul_eq_mul] at hz
  have he : (z.natAbs:ℝ) = |(z:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  refine ⟨z.natAbs,?_,by rw [he,← abs_mul,hz,abs_of_pos hx]⟩
  intro ht
  have hu := Int.natAbs_eq_zero.mp ht
  simp only [hu,Int.cast_zero,zero_mul] at hz
  exact hx.ne hz

theorem two_logs_dense (S : AddSubgroup ℝ) (h2 : log 2 ∈ S) (h3 : log 3 ∈ S) :
    Dense (S : Set ℝ) := by
  rcases S.dense_or_isCyclic with h|h
  · exact h
  obtain ⟨u,hu⟩ := S.isAddCyclic_iff_exists_zmultiples_eq.mp h
  rw [← hu] at h2 h3
  obtain ⟨a,_,ha⟩ := real_generator (log_pos (by norm_num)) h2
  obtain ⟨b,hb,hb'⟩ := real_generator (log_pos (by norm_num)) h3
  exfalso
  apply logarithm_independence a b hb
  rw [← ha,← hb',mul_left_comm]

def stableShifts (w : Sequence) : AddSubgroup ℝ where
  carrier := {s | Tendsto (fun n => shiftVariation (rankDensity (w n)) s) atTop (𝓝 0)}
  zero_mem' := by simp [oscillation_zero]
  add_mem' := by
    intro s t hs ht
    simp only [mem_ofPred_eq] at hs ht ⊢
    have hl := hs.add ht
    rw [add_zero] at hl
    exact squeeze_zero (fun _ => oscillation_nonnegative _ _)
      (fun n => oscillation_subadditive (lift_integrable (w n)) s t) hl
  neg_mem' := by
    intro s hs
    simp only [mem_ofPred_eq,oscillation_even] at hs ⊢
    exact hs

theorem stable_copy {w : Sequence} (hw : ∀ n, Antitone (w n)) {q : ℕ} [NeZero q]
    (h : Tendsto (fun n => copyError (w n) q) atTop (𝓝 0)) : log q ∈ stableShifts w := by
  have he := h.const_mul 2
  rw [mul_zero] at he
  exact squeeze_zero (fun _ => oscillation_nonnegative _ _)
    (fun n => oscillation_copy q (w n) (hw n)) he

theorem vanishing_copy {w : Sequence} {q : ℕ} [NeZero q] {x : ℝ}
    (h : Tendsto (fun n => log (n+1:ℕ)*copyError (w n) q) atTop (𝓝 x)) :
    Tendsto (fun n => copyError (w n) q) atTop (𝓝 0) := by
  apply (h.div_atTop log_rank_limit).congr'
  filter_upwards [log_rank_limit.eventually (eventually_gt_atTop (0:ℝ))] with n hn
  exact mul_div_cancel_left₀ _ hn.ne'

end Borrowing
