module

public import FlagResolution.ShortTest

/-! # Summing the passage inequalities over an infinite lattice -/

@[expose] public section
noncomputable section
namespace FlagResolution.Ladder
open MeasureTheory Filter Topology

def token (x : ℝ) (w : Draw) := min (1/(w.dim:ℝ)) (w.read (.C x))
def charge (P : Law) (x : ℝ) := ∫ ω, token x (P.run ω) ∂P.μ

theorem token_mean (P : Law) (x : ℝ) : Report P (token x) (charge P x) :=
  ⟨P.inv_integrable.inf (P.records (.C x)),rfl⟩

variable {q : ℝ → ℝ} {P : Law} {s : Set ℝ}
  (e : P.matchesOn (flat q) s) (symm : ∀ x, q (-x) = 1 - q x)
  (neg : ∀ x ∈ s, -x ∈ s)

include e in
theorem cap {x : ℝ} (a : x ∈ s) : charge P x ≤ q x := by
  have w := (token_mean P x).mono (Report.read P (.C x)) fun _ => min_le_right _ _
  rw [e (.C x) a,flat] at w
  exact w

include e symm neg
theorem slack_zero {x : ℝ} (a : x ∈ s) : slack P.mean x = 0 := by
  have b := neg x a
  rw [slack,e (.CA x (-x)) ⟨a,b⟩,e (.CB x (-x)) ⟨a,b⟩,
    e (.A (-x)) b,e (.B (-x)) b,e (.C x) a]
  simp [flat,pair,symm x]
  ring

theorem initial (z : 0 ∈ s) : P.invDim ≤ charge P 0 := by
  have u := (inverse_mean P).mono (((Report.read P (.AB 0 0)).add
    (slack_mean P 0)).add (token_mean P 0)) start
  rw [slack_zero e symm neg z,e (.AB 0 0) ⟨z,z⟩] at u
  simpa [flat,pair] using u

theorem local_bound {x y : ℝ} (a : x ∈ s) (b : y ∈ s) (z : 0 ≤ x) (lt : x < y) :
    charge P x ≤ cost q x y + charge P y := by
  have u := (token_mean P x).mono (((Report.read P (corner x y)).add
    (slack_mean P y)).add (token_mean P y)) fun w => descend w x y
  rw [slack_zero e symm neg b,e (corner x y) ⟨a,neg y b,neg y b⟩,
    corner_value symm z lt,add_zero] at u
  exact u

end FlagResolution.Ladder

namespace FlagResolution.Grid.Profile
open Filter Topology Ladder
variable {q : ℝ → ℝ} {h : ℝ} {P : Law} {s : Set ℝ}
  (p : Profile q h) (e : P.matchesOn (flat q) s) (neg : ∀ x ∈ s, -x ∈ s)
  (sub : grid h ⊆ s)

theorem grid_nat (h : ℝ) (n : ℕ) : (n:ℝ)*h ∈ grid h := ⟨n,by simp⟩

theorem drop_cost (q : ℝ → ℝ) (h : ℝ) (n : ℕ) :
    cost q (n*h) (((n+1:ℕ):ℝ)*h) = drop q h n - drop q h (n+1) := by
  simp only [cost,drop,radius,Nat.cast_add,Nat.cast_one]
  rw [show 2*(((n:ℝ)+1)*h)-n*h = ((n:ℝ)+1+1)*h by ring]
  ring

include p e neg sub

theorem march (i n : ℕ) :
    charge P (i*h) - drop q h i ≤ charge P (((i+n:ℕ):ℝ)*h) - drop q h (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply ih.trans
    have u := local_bound e p.symm neg (sub (grid_nat h (i+n)))
      (sub (grid_nat h (i+n+1))) (mul_nonneg (Nat.cast_nonneg _) p.pos.le)
      (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self _) p.pos)
    rw [drop_cost] at u
    rw [← Nat.add_assoc]
    linarith

theorem charge_cap (i : ℕ) : charge P (i*h) ≤ drop q h i := by
  have t := p.last.comp (tendsto_atTop_mono (f := fun n : ℕ => n) (g := fun n => i+n)
    (fun _ => Nat.le_add_left _ _) tendsto_id)
  suffices charge P (i*h) - drop q h i ≤ 0 from sub_nonpos.mp this
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds t
  intro n
  exact (march p e neg sub i n).trans ((sub_le_self _ (p.nonneg _)).trans
    (cap e (sub (grid_nat h _))))

omit e neg sub in
theorem maximum (P : Law) (fit : P.matchesOn (flat q) (grid h)) :
    P.invDim ≤ q 0 - q h := by
  have r := charge_cap p fit (fun _ => grid_neg) (Set.Subset.refl _) 0
  exact (initial fit p.symm (fun _ => grid_neg) (grid_zero h)).trans
    (by simpa [drop,radius] using r)

end FlagResolution.Grid.Profile
