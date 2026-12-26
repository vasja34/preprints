module

public import SmithLayers.FirstLift

@[expose] public section

noncomputable section
namespace SmithLayers.Controls

open SmithLayers.Integral SmithLayers.Measure Matrix
variable {B E : Type} [Fintype B] (p : Nat.Primes) (M : Matrix E B ℤ)
open ArithmeticProofFramework

theorem multiplied [Fintype E] [DecidableEq B] {q : B → ℤ} (s : Smith M q) :
    Smith ((p.val : ℤ) • M) ((p.val : ℤ) • q) := by
  obtain ⟨V,W,X,Y,v,w,x,y⟩ := s.1.reform
  constructor
  · apply Reform.rectangular
    rw [Matrix.diagonal_smul]
    exact ⟨V,W,X,Y,v,w,by rw [Matrix.smul_mul,Matrix.mul_smul,x],
      by rw [Matrix.mul_smul,y,Matrix.smul_mul]⟩
  exact ⟨fun i => mul_nonneg (Int.natCast_nonneg _) (s.2.1 i),
    fun i j => (s.2.2 i j).imp (mul_dvd_mul_left _) (mul_dvd_mul_left _)⟩

theorem one_iff (z : ℤ) :
    padicValInt p.val ((p.val : ℤ)*z) = 1 ↔ (z : ZMod p.val) ≠ 0 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  by_cases t : z = 0
  · simp [t]
  rw [padicValInt.mul (Int.natCast_ne_zero.mpr p.2.ne_zero) t,padicValInt.self p.2.one_lt,
    Nat.add_eq_left,padicValInt.eq_zero_iff,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [t,p.2.ne_one]

theorem divided_rank [Fintype E] [DecidableEq B] :
    Nat.card (beta p ((p.val : ℤ) • M)).range =
      p.val ^ (intMatrixCast (ZMod p.val) M).rank := by
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨q,s⟩ := smith_exists M
  rw [beta_range p _ (multiplied p M s),field_rank s.1.reform]
  congr 2
  exact Finset.filter_congr (fun i _ => one_iff p (q i))

end SmithLayers.Controls
