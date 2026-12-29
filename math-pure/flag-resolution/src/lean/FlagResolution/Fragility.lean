module

public import FlagResolution.FiveCuts
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A maximal exact dimension requirement can disappear under tiny errors -/

@[expose] public section
noncomputable section
namespace FlagResolution.Reader
open Chains Real Ladder

theorem four : 2*Q 4 < 1/10000 := by
  have u := gaussian_ratio 3 (one_pos : (0:ℝ) < 1)
  have s : (28:ℝ) < exp (7/2) := by
    rw [show (7:ℝ)/2 = 3*1+1/2 by ring,exp_add,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,exp_natCast_mul]
    have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 3
    linarith [mul_le_mul b (add_one_le_exp ((1:ℝ)/2)) (by norm_num) (by positivity)]
  rw [show (3:ℝ)+1 = 4 by norm_num,
    show -((1:ℝ)*3+1^2/2) = -(7/2) by norm_num,exp_neg,inv_mul_eq_div] at u
  have t := (le_div_iff₀ (exp_pos _)).mp u
  nlinarith [gaussian_pos 4,three]

theorem fragile {n : ℕ} {v : ℕ → ℝ} (g : Mesh v n)
    (wide : ∀ i ≤ n, 0 < i → 4 ≤ v i) (z : ∀ i ≤ n, v i ∈ grid 1)
    (K : Type) [Field K] :
    (atom K 1 0).dim = 2 ∧ Close (atom K 1 0).read (flat Q) (1/10000) (Ladder.tests v n) := by
  refine ⟨atom_dim _ _ _,fun j hj => ?_⟩
  rw [atom_read K one_pos _ (levels z (grid_zero _) (fun _ => grid_neg) hj),
    show radius 1 0 = 1 by simp [radius]]
  have exact0 (i : ℕ) (h : i ≤ n) :
      0 ≤ Q (v i) - ramp 1 (v i) ∧ Q (v i) - ramp 1 (v i) ≤ Q 4 := by
    rcases i.eq_zero_or_pos with rfl|b
    · rw [g.start,gaussian_half,ramp_half one_pos,sub_self]
      exact ⟨le_rfl,gaussian_nn _⟩
    have e := wide i h b
    rw [ramp_zero one_pos (by linarith : 1 ≤ v i),sub_zero]
    exact ⟨gaussian_nn _,gaussian_strict.antitone e⟩
  rcases Set.mem_insert_iff.mp hj with rfl|p
  · norm_num [flat,pair]
  rcases p with p | ⟨i,a,rfl⟩
  · simp only [Set.mem_iUnion] at p
    obtain ⟨i,e,q⟩ := p
    obtain ⟨l,u⟩ := exact0 i (Nat.le_of_lt_succ (Finset.mem_range.mp e))
    simp only [panel,Set.mem_insert_iff,Set.mem_singleton_iff] at q
    rcases q with rfl|rfl|rfl|rfl|rfl <;>
      simp [flat,pair,ramp_symm one_pos,gaussian_neg] <;> rw [abs_le] <;> constructor <;> linarith [four]
  · have f := g.inc i a
    have s := wide (i+1) a (by omega)
    have t : 4 ≤ 2*v (i+1)-v i := by linarith
    have d := gaussian_strict.antitone s
    have b := gaussian_strict.antitone t
    have l := exact0 i a.le
    rw [corner_value (ramp_symm one_pos) (g.nn a.le) f,corner_value gaussian_neg (g.nn a.le) f,
      cost,cost,ramp_zero one_pos (by linarith : 1 ≤ v (i+1)),
      ramp_zero one_pos (by linarith : 1 ≤ 2*v (i+1)-v i),abs_le]
    constructor <;> linarith [four,gaussian_nn (v (i+1)),gaussian_nn (2*v (i+1)-v i)]

theorem contrast (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] :
    IsLeast {D | ∃ P : Law, Build.fits (Chains.reverse n) n P ∧ P.capped D} (2^(n+1)) ∧
    (atom K 1 0).dim = 2 ∧
    Close (atom K 1 0).read (flat Q) (1/10000) (Ladder.tests (Chains.reverse n) n) := by
  refine ⟨sharp_ladder n,fragile (reverse_mesh n) ?_ (fun _ _ => grid_level _ _ _) K⟩
  intro i h p
  apply le_trans _ ((reverse_mesh n).mono (i:=1) p h)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have t : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  simp only [Chains.reverse,level,show 3+k-1=2+k by omega,mul_one,pow_add]
  push_cast
  linarith

end FlagResolution.Reader
