module

public import ArithmeticFoundation.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt
public import SmithLayers.SmithLengths
public import SmithLayers.Classification

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

open SmithLayers.Integral
variable {B E W I : Type} [Fintype B] [Fintype E] [Fintype W] [Fintype I]
  [DecidableEq B] [DecidableEq W] [DecidableEq I] {D : Data}

theorem value_eq (p : Nat.Primes) (q : ℤ) :
    padicValInt p.val q = q.natAbs.factorization p.val := by
  rw [padicValInt,Nat.factorization_def _ p.property]

omit [DecidableEq W] in
theorem sum_exponents (p : Nat.Primes) (q : W → ℤ) :
    ∑ i, padicValInt p.val (q i) = (volume q).factorization p.val := by
  rw [volume_all, Nat.factorization_prod_apply (by
    intro i _
    split
    · exact one_ne_zero
    · exact Int.natAbs_ne_zero.mpr ‹q i ≠ 0›)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases z : q i = 0
  · simp [z,padicValInt.zero]
  rw [ite_eq_right z,value_eq]

def weighted (D : Data) (M : Matrix E B ℤ) (R : D.q.M.Sub B) (p : Nat.Primes) : ℝ :=
  Real.log p.val * (full D p M R).toReal

theorem log_index (h : Arithmetic D) (S : D.q.M.Sub I)
    {G : Matrix E B ℤ} {q : W → ℤ} (g : Smith G q) :
    HasSum (weighted D (amp I G) (copies B S))
      ((dim D.q.M S).toReal * Real.log ((columns G).relIndex (saturation (columns G)))) := by
  rw [g.1.index,mul_comm]
  have e := has_sum_log_mul_padic_val_int (volume q : ℤ)
  rw [Int.cast_natCast,Nat.abs_cast] at e
  refine (e.mul_right (dim D.q.M S).toReal).congr_fun ?_
  intro p
  rw [weighted,(smith_repeated h p S g 0).1,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    sum_exponents,value_eq,Int.natAbs_natCast,mul_assoc]

theorem full_from_diagonal (h : Arithmetic D) (p : Nat.Primes) (S : D.q.M.Sub I)
    {G : Matrix E B ℤ} {q : W → ℤ} (g : Smith G q) :
    full D p (amp I G) (copies B S) =
      (↑(((columns G).relIndex (saturation (columns G))).factorization p.val) : ℝ≥0∞) *
        dim D.q.M S := by
  rw [(smith_repeated h p S g 0).1,sum_exponents,g.1.index]


end SmithLayers.Measure
