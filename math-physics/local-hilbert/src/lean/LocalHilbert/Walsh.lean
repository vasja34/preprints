module

public import LocalHilbert.Projectors
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Real Walsh coefficients for Hilbert-valued functions, with unnormalised sums. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset Module
open scoped Classical RealInnerProductSpace
variable {k : ℕ}

theorem flip {A : Mat k} (hn : A ≠ 0) : ∃ B : Mat k, tr (B*A) = 1 := by
  obtain ⟨u,h⟩ := not_forall.mp (show ¬∀ u, A u = 0 from fun e => hn (LinearMap.ext e))
  obtain ⟨v,hv⟩ := detected h
  exact ⟨dyad u v,by rw [tr,LinearMap.trace_mul_comm]; exact (test A u v).trans hv⟩

def chi (B A : Mat k) := sign (tr (B*A))

theorem chi_right (B A X : Mat k) : chi B (A+X) = chi B A * chi B X := by
  rw [chi,mul_add,tr,map_add,sign_add]; rfl

theorem chi_left (B C A : Mat k) : chi (B+C) A = chi B A * chi C A := by
  rw [chi,add_mul,tr,map_add,sign_add]; rfl

theorem chi_total (A : Mat k) :
    ∑ B, chi B A = if A = 0 then (Fintype.card (Mat k) : ℝ) else 0 := by
  split_ifs with h
  · subst A
    simp [chi,tr]
  obtain ⟨C,hC⟩ := flip h
  have hc : chi C A = -1 := by rw [chi,hC,sign_one]
  have hs := Equiv.sum_comp (Equiv.addRight C) (fun B : Mat k => chi B A)
  simp only [Equiv.coe_addRight,chi_left,hc,mul_neg_one,sum_neg_distrib] at hs
  linarith

theorem orthogonal (A X : Mat k) :
    ∑ B, chi B A * chi B X = if A = X then (Fintype.card (Mat k) : ℝ) else 0 := by
  simp_rw [← chi_right]
  rw [chi_total,← neg_vec X,← sub_eq_add_neg,sub_eq_zero,neg_vec]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def transform (f : Mat k → H) (B : Mat k) : H := ∑ A, chi B A • f A

theorem parseval (f : Mat k → H) :
    ∑ B, ‖transform f B‖^2 = (Fintype.card (Mat k) : ℝ) * ∑ A, ‖f A‖^2 := by
  have hw (B : Mat k) :
      ‖transform f B‖^2 = ∑ A, ∑ X, (chi B A * chi B X) * ⟪f A, f X⟫ := by
    simp only [← real_inner_self_eq_norm_sq,transform,sum_inner,inner_sum,real_inner_smul_left,
      real_inner_smul_right,mul_assoc]
    exact sum_congr rfl fun A _ => sum_congr rfl fun X _ => by rw [real_inner_comm]
  simp_rw [hw]
  rw [sum_comm]
  rw [mul_sum]
  apply sum_congr rfl
  intro A _
  rw [sum_comm]
  simp_rw [← sum_mul,orthogonal,ite_mul,zero_mul]
  simp

theorem shifted (f : Mat k → H) (B S : Mat k) :
    transform (fun A => f (A+S)) B = chi B S • transform f B := by
  rw [transform,transform,smul_sum]
  apply Fintype.sum_equiv (Equiv.addRight S)
  intro A
  have he : chi B S * (chi B A * chi B S) = chi B A := by
    rw [mul_left_comm,show chi B S * chi B S = 1 from sign_sq _,mul_one]
  simp only [Equiv.coe_addRight,chi_right,smul_smul,he]

def energy (f : Mat k → H) (S : Mat k) : ℝ := ∑ A, dist (f (A+S)) (f A)^2

theorem diagonal (f : Mat k → H) (S : Mat k) :
    (Fintype.card (Mat k) : ℝ) * energy f S =
      ∑ B, hit (tr (B*S)) * (4*‖transform f B‖^2) := by
  unfold energy
  simp_rw [dist_eq_norm]
  rw [← parseval (fun A => f (A+S)-f A)]
  apply sum_congr rfl
  intro B _
  have h : transform (fun A => f (A+S)-f A) B =
      (chi B S - 1) • transform f B := by
    rw [sub_smul,one_smul,← shifted]
    simp only [transform,smul_sub,sum_sub_distrib]
  rw [h,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,chi]
  rcases bit_cases (tr (B*S)) with ht|ht <;> rw [ht] <;> norm_num

end LocalHilbert
