import SplitArithmetic.Torsion
import SplitArithmetic.Minimum

/-! The weight count and the integral rank in the realization test
really do refer to the same number. -/
namespace SplitArithmetic.Discovery
open Matrix Module SplitArithmetic.Flag
variable {ι G : Type} [DecidableEq ι] [Fintype ι] [AddCommGroup G]

def relationQ (r : ι → ι × ι) : Matrix ι ι ℚ :=
  1 - (fork r).map (Int.castRingHom ℚ)

theorem relation_matrix (r : ι → ι × ι) :
    (relationQ r).mulVecLin = rationalB (fork r) := by
  apply LinearMap.ext
  intro x
  rw [relationQ,mulVecLin_apply,sub_mulVec,one_mulVec]
  rfl

theorem as_weights (r : ι → ι × ι) :
    silent r ∅ = (relationQ r)ᵀ.mulVecLin.ker := by
  have e (x : ι → ℚ) (i : ι) :
      ((relationQ r)ᵀ *ᵥ x) i = x i - (x (r i).1+x (r i).2) := by
    rw [relationQ,transpose_sub,transpose_one,sub_mulVec,one_mulVec,Pi.sub_apply]
    change x i - (∑ j, ((fork r j i:ℤ):ℚ) * x j) = _
    simp [fork,piece_at,add_mul,ite_mul,Finset.sum_add_distrib]
  ext x
  constructor
  · intro k
    exact funext fun i => (e x i).trans (sub_eq_zero.mpr (k.1 i))
  intro k
  have h : (relationQ r)ᵀ *ᵥ x = 0 := k
  exact ⟨fun i => sub_eq_zero.mp ((e x i).symm.trans (congrFun h i)),by simp⟩

theorem weight_rank {r : ι → ι × ι} {g : Col ι →ₗ[ℤ] G} (p : Build.Presents (fork r) g) :
    free r ∅ = finrank ℤ G := by
  have z := same_rank (canonical (fork r)) p
  have x := (relationQ r)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rank_transpose,← finrank_range_mulVecLin,
    ← as_weights,relation_matrix] at x
  have l := (rationalB (fork r)).range.finrank_quotient_add_finrank
  rw [show finrank ℚ (ι → ℚ) = finrank ℚ (Space ι) from rfl] at x
  rw [← z]
  exact Nat.add_left_cancel (x.trans ((add_comm _ _).trans l).symm)

theorem minimum [Nonempty ι] {r : ι → ι × ι} {g : Col ι →ₗ[ℤ] G}
    (s : Sheet (fork r)) (p : Build.Presents (fork r) g) :
    2*finrank ℤ G+1 ≤ Fintype.card ι ∧
      (2*finrank ℤ G+1 = Fintype.card ι ↔ returnTree r) := by
  rw [← weight_rank p]
  exact sharp s

end SplitArithmetic.Discovery
