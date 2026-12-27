module

public import FieldView.Signs

@[expose] public section

/-! Two input objects, one threshold experiment. M counts all coordinates.
The fields of GraphData record the graph-kernel and quotient calculations from
the paper, before their subtraction. In particular they do not specify a
transport price, the variance of a sum or a centered quantile integral. -/
namespace FieldView
noncomputable section
open Finset

def tent (a p : ℝ) := min (p/a) ((1-p)/(1-a))

structure GraphData (n : ℕ) (p u v : ℕ → ℝ) (M r a : ℝ) : Prop where
  positive : 0 < M
  left : 0 < a
  right : a < 1
  budget : ∃ m x y : ℝ, m+x+y = a*M ∧
    ∀ i < n,
      (p i ≤ a →
        M*u i = (m-r+x)*(p i/a) ∧
        M*v i = y*(p i/a)) ∧
      (a < p i →
        let w := (p i-a)/(1-a)
        M*u i = m-r*(1-w)+x+(M/2-m-x)*w ∧
        M*v i = y+(M/2-y)*w)

theorem low_side {a p : ℝ} (ha : 0 < a) (hb : a < 1) (le : p ≤ a) :
    tent a p = p/a := by
  refine min_eq_left ?_
  rw [div_le_div_iff₀ ha (by linarith)]
  linarith

theorem high_side {a p : ℝ} (ha : 0 < a) (hb : a < 1) (le : a ≤ p) :
    tent a p = (1-p)/(1-a) := by
  refine min_eq_right ?_
  rw [div_le_div_iff₀ (by linarith) ha]
  linarith

theorem top_share {a : ℝ} (ha : 0 < a) (hb : a < 1) (p : ℝ) :
    a*(1-a)*tent a p = min p a - a*p := by
  have hb' : 0 < 1-a := sub_pos.mpr hb
  rcases le_total p a with h | h
  · rw [low_side ha hb h, min_eq_left h]
    field_simp
  · rw [high_side ha hb h,min_eq_right h]
    field_simp

variable {n : ℕ} {p u v : ℕ → ℝ} {M r a : ℝ}

theorem graph_profile (f : GraphData n p u v M r a) {i : ℕ} (hi : i < n) :
    M*(p i-u i-v i) = r*tent a (p i) := by
  obtain ⟨m,x,y,sizes,cal⟩ := f.budget
  have ha := f.left
  have hb := sub_pos.mpr f.right
  rcases le_or_gt (p i) a with h | h
  · obtain ⟨l,q⟩ := (cal i hi).1 h
    rw [low_side ha f.right h,mul_sub,mul_sub,l,q]
    have hy : y = a*M-m-x := by linarith
    rw [hy]
    field_simp
    ring
  · obtain ⟨l,q⟩ := (cal i hi).2 h
    rw [high_side ha f.right h.le,mul_sub,mul_sub,l,q]
    have hy : y = a*M-m-x := by linarith
    rw [hy]
    field_simp
    ring

def normalized (M a C : ℝ) := M*a*(1-a)*C

/-- Integrated upper quantile, computed by the jumps of the selected and
baseline sublaws. No prior calculation of a missing amount is used here. -/
def centered (n : ℕ) (z p : ℕ → ℝ) (a : ℝ) :=
  moment n z (fun i => min (p i) a) - moment n z (fun i => a*p i)

theorem centered_gaps (z : ℕ → ℝ) (hp : Tail n p 1) (ha : 0 < a) (hb : a < 1) :
    centered n z p a = ∑ i ∈ range n, gaps z i * (min (p i) a - a*p i) := by
  unfold centered
  apply moment_difference
  · simp [hp.start,ha.le]
  · simp [hp.start]
  · simp [hp.finish,hb.le]

theorem cross (z : ℕ → ℝ) (hp : Tail n p 1) (f : GraphData n p u v M r a) :
    normalized M a (area n (gaps z) p u v) = r * centered n z p a := by
  unfold normalized area
  rw [centered_gaps z hp f.left f.right,mul_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  calc
    _ = (a*(1-a)) * gaps z i * (M*(p i-u i-v i)) := by ring
    _ = _ := by
      rw [graph_profile f (mem_range.mp hi),← top_share f.left f.right]
      ring

theorem transport_junction (z : ℕ → ℝ) (h : Reports n p u v)
    (f : GraphData n p u v M r a) (g : ∀ i < n, 0 ≤ gaps z i) :
    ∃ x y, Feasible n p x y ∧
    (∀ x' y', Feasible n p x' y' → charge n (gaps z) u x + charge n (gaps z) v y ≤
       charge n (gaps z) u x' + charge n (gaps z) v y') ∧
      normalized M a (charge n (gaps z) u x + charge n (gaps z) v y) =
       r * centered n z p a := by
  obtain ⟨⟨x,y,ok,e⟩,b⟩ := best_repair h g
  exact ⟨x,y,ok,fun x' y' hh => e.le.trans (b x' y' hh),e.symm ▸ cross z h.mass f⟩

theorem fluctuation_junction (z : ℕ → ℝ) (h : Reports n p u v)
    (f : GraphData n p u v M r a) :
    normalized M a ((shiftedSquare n z (upper u v) (lower p u v) (-1) -
      shiftedSquare n z (upper u v) (lower p u v) 1)/4) = r * centered n z p a := by
  rw [two_interventions z 1 h]
  have b (x : ℝ) : 4*1*x/4 = x := by ring
  rw [b]
  exact cross z h.mass f

end
end FieldView
