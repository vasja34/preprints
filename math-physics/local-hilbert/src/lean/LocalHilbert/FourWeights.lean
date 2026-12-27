module

public import LocalHilbert.FourBits

/-! Two uses of a weighted sign list. The optional last frequency Z is
needed for the guarantee. No restriction to rank-one frequencies is made. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Four
open Finset

abbrev Weights := Fin 15 → ℕ

/-- Divide by the nonzero vector of code i+1 in the chosen field coordinates. -/
def recode : Fin 15 → Mat 4 := ![
  mat 1 2 4 8, mat 9 1 2 4, mat 14 15 13 9, mat 13 9 1 2, mat 11 5 10 7,
  mat 7 14 15 13, mat 6 12 11 5, mat 15 13 9 1, mat 2 4 8 3, mat 12 11 5 10,
  mat 5 10 7 14, mat 10 7 14 15, mat 4 8 3 6, mat 3 6 12 11, mat 8 3 6 12]

def mask (i j : Fin 15) : Form 4 := (phi j.succ).comp (recode i)
def step (i j : Fin 15) := dyad (u i.succ) (mask i j)

theorem available : ∀ i j, u (Fin.succ i) ≠ 0 ∧ ∃ t, mask i j (u t) ≠ 0 := by
  decide +kernel

theorem short_step (i j) : rank (step i j) = 1 := by
  obtain ⟨h,t,ht⟩ := available i j
  refine rank_dyad h (fun he => ht ?_)
  rw [he]
  rfl

def charge (w : Weights) (i : Fin 15) (x : Vec 4) : ℕ :=
  ∑ j, w j * pulse (mask i j x)

def totalVotes (w : Weights) (B : Mat 4) : ℕ :=
  ∑ i, charge w i (B (u i.succ))

theorem cast_votes (w : Weights) (B : Mat 4) :
    (totalVotes w B : ℝ) = ∑ i, ∑ j, (w j : ℝ) * hit (tr (B * step i j)) := by
  simp only [totalVotes,charge,Nat.cast_sum,Nat.cast_mul,pulse_cast,step,test]

abbrev Slots := Option (Fin 15 × Fin 15)
abbrev Screen := EuclideanSpace ℝ Slots

def freq : Slots → Mat 4
  | none => Z
  | some p => step p.1 p.2

def coeff (w : Weights) (q : ℕ) : Slots → ℕ
  | none => q
  | some p => w p.2

def signs (w : Weights) (q : ℕ) (r : ℝ) (A : Mat 4) : Screen :=
  WithLp.toLp 2 fun i =>
    Real.sqrt (coeff w q i) * chi (freq i) A / (2 * Real.sqrt r)

theorem length_sq (w : Weights) (q : ℕ) {r : ℝ} (hr : 0 < r) (A B : Mat 4) :
    dist (signs w q r (A+B)) (signs w q r A)^2 =
      ((q * direct B + totalVotes w B : ℕ) : ℝ) / r := by
  have hslot (i : Slots) :
      dist (signs w q r (A+B) i) (signs w q r A i)^2 =
      (coeff w q i : ℝ) * hit (tr (B * freq i)) / r := by
    let P := freq i
    have eq : chi P B = sign (tr (B * P)) := by
      rw [chi,tr,tr,LinearMap.trace_mul_comm]
    have hw : chi P A ^ 2 = 1 := by rw [sq]; exact sign_sq _
    change dist (Real.sqrt (coeff w q i) * chi P (A+B) / _)
      (Real.sqrt (coeff w q i) * chi P A / _) ^ 2 = _ * hit (tr (B * P)) / _
    rw [Real.dist_eq,sq_abs,div_sub_div_same,← mul_sub,chi_right,eq,
      div_pow,mul_pow,mul_pow,Real.sq_sqrt hr.le,Real.sq_sqrt (by positivity)]
    rcases bit_cases (tr (B * P)) with h|h <;> rw [h] <;>
      simp only [sign_zero,sign_one,hit_zero,hit_one] <;> ring_nf
    rw [hw]
    ring
  rw [EuclideanSpace.dist_sq_eq]
  simp_rw [hslot]
  rw [← sum_div,Fintype.sum_option,Fintype.sum_prod_type,Nat.cast_add,Nat.cast_mul,
    cast_votes,direct_eq,pulse_cast]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The weighted total against arbitrary Walsh mass is limited by the short cap. -/
theorem ceiling {f : Mat 4 → H} (h : Short f 1) (w : Weights) :
    ∑ B, (totalVotes w B : ℝ) * (4*‖transform f B‖^2) ≤
      (Fintype.card (Mat 4) : ℝ)^2 * (15 * (∑ j, (w j : ℝ))) := by
  let g : ℝ := Fintype.card (Mat 4)
  have edge (i j) : energy f (step i j) ≤ g := by
    simpa [energy,g] using sum_le_sum (s:=univ) fun A _ => h A _ (short_step i j)
  have hw (i j) :
      (∑ B, (w j : ℝ) * hit (tr (B * step i j)) * (4*‖transform f B‖^2)) ≤
        g^2 * (w j : ℝ) := by
    simp_rw [mul_assoc (w j : ℝ)]
    rw [← mul_sum,← diagonal]
    change (w j : ℝ) * (g * energy f (step i j)) ≤ _
    calc
      _ ≤ (w j : ℝ) * (g * g) := by gcongr; exact edge i j
      _ = _ := by ring
  simp_rw [cast_votes,sum_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : Fin 15, ∑ j, g^2 * (w j : ℝ) := by
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      exact sum_le_sum fun j _ => hw i j
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
      unfold g
      push_cast
      ring

end LocalHilbert.Four
