module

public import LocalHilbert.Sharp

/-! Lists are multisets. Repeating an entry gives it another unit of weight. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset
open scoped Classical
variable {k : ℕ}
abbrev Pair (k : ℕ) := Vec k × Form k

def pulse (x : Bit) : ℕ := if x = 0 then 0 else 1

theorem pulse_cast (x : Bit) : (pulse x : ℝ) = hit x := by
  unfold pulse hit
  split <;> norm_num

def votes (l : List (Pair k)) (B : Mat k) : ℕ :=
  (l.map (fun p => pulse (p.2 (B p.1)))).sum

theorem votes_sum (l : List (Pair k)) (B : Mat k) :
    (votes l B : ℝ) = ∑ i : Fin l.length, hit (tr (B * dyad (l.get i).1 (l.get i).2)) := by
  let g (p : Pair k) := pulse (p.2 (B p.1))
  have he : votes l B = ∑ i : Fin l.length, g (l.get i) := by
    change votes l B = ∑ i, (g ∘ l.get) i
    rw [← List.sum_ofFn (f:= g ∘ l.get),← List.map_ofFn,List.ofFn_get]
    rfl
  rw [he,Nat.cast_sum]
  simp only [g,pulse_cast,test]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem test_list (l : List (Pair k)) (f : Mat k → H) :
    (Fintype.card (Mat k) : ℝ) * (∑ i, energy f (dyad (l.get i).1 (l.get i).2)) =
      ∑ B, (votes l B : ℝ) * (4*‖transform f B‖^2) := by
  rw [mul_sum]
  simp_rw [diagonal,votes_sum,sum_mul]
  rw [sum_comm]

def picture (l : List (Pair k)) (r : ℝ) (A : Mat k) :
    EuclideanSpace ℝ (Fin l.length) :=
  WithLp.toLp 2 fun i => chi (dyad (l.get i).1 (l.get i).2) A / (2*Real.sqrt r)

theorem picture_sq (l : List (Pair k)) {r : ℝ} (hr : 0 < r) (A B : Mat k) :
    dist (picture l r (A+B)) (picture l r A)^2 = (votes l B : ℝ) / r := by
  rw [EuclideanSpace.dist_sq_eq,votes_sum,sum_div]
  apply sum_congr rfl
  intro i _
  let P := dyad (l.get i).1 (l.get i).2
  have eq : chi P B = sign (tr (B * P)) := by
    rw [chi,tr,tr,LinearMap.trace_mul_comm]
  have hw : chi P A ^ 2 = 1 := by rw [sq]; exact sign_sq _
  change dist (chi P (A+B) / _) (chi P A / _) ^ 2 = hit (tr (B * P)) / _
  rw [Real.dist_eq,sq_abs,chi_right,eq,div_sub_div_same,div_pow,mul_pow,Real.sq_sqrt hr.le]
  rcases bit_cases (tr (B * P)) with h|h <;> rw [h] <;> simp only [sign_zero,sign_one,
    hit_zero,hit_one] <;> field_simp <;> nlinarith only [hw]

end LocalHilbert
