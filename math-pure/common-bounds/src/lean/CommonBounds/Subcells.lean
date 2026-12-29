module

public import CommonBounds.Allocation

/-! # Uniform interpolation error inside one of the selected subcells -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {q d : ℝ → ℝ} {k i : ℕ} {u v x ε s L : ℝ}

theorem Tent.secant_increment (h : Tent q) (g : i < k) (l : mark k i ≤ u) (a : u ≤ v)
    (r : v ≤ mark k (i+1)) :
    padded k (inputDiagonal q) i*(v-u) ≤ inputDiagonal q v-inputDiagonal q u ∧
    inputDiagonal q v-inputDiagonal q u ≤ padded k (inputDiagonal q) (i+2)*(v-u) := by
  rcases a.eq_or_lt with e|e
  · simp [e]
  have z := h.secant_band g l e r
  rwa [betweenSlope,le_div_iff₀ (sub_pos.mpr e),div_le_iff₀ (sub_pos.mpr e)] at z

theorem Tent.sag (h : Tent q) (g : i < k) (l : mark k i ≤ u) (a : u ≤ x)
    (b : x ≤ v) (r : v ≤ mark k (i+1)) :
    (v-x)*inputDiagonal q u + (x-u)*inputDiagonal q v - (v-u)*inputDiagonal q x ≤
      (v-u)^2*outerWidth k (inputDiagonal q) i/4 := by
  have p := (h.secant_increment g l a (b.trans r)).1
  have m := (h.secant_increment g (l.trans a) b r).2
  have y := mul_nonneg (sq_nonneg (v-x-(x-u))) (h.width_nonneg g)
  unfold outerWidth at y ⊢
  linarith only [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr b),
    mul_le_mul_of_nonneg_left m (sub_nonneg.mpr a),y]

theorem Tent.noisy_segment (h : Tent q) (g : i < k) (l : mark k i ≤ u) (a : u ≤ x)
    (b : x ≤ v) (r : v ≤ mark k (i+1)) (z : u < v)
    (o : |d u-inputDiagonal q u| ≤ ε) (p : |d v-inputDiagonal q v| ≤ ε)
    (eq : (v-u)*s = (v-x)*d u+(x-u)*d v)
    (e : (v-u)*outerWidth k (inputDiagonal q) i/4 ≤ L) :
    |s-inputDiagonal q x| ≤ ε+L := by
  have k0 : 0 < k := by omega
  have c := h.bend ((mark_node k0 g.le).1.1.trans l) a b (r.trans (mark_node k0 g).1.2)
  have f := h.sag g l a b r
  have t := sub_pos.mpr z
  have e0 := le_trans (div_nonneg (mul_nonneg t.le (h.width_nonneg g)) (by norm_num : (0:ℝ) ≤ 4)) e
  obtain ⟨o₁,o₂⟩ := abs_le.mp o
  obtain ⟨p₁,p₂⟩ := abs_le.mp p
  unfold Chord at c
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ t
  · have y := mul_le_mul_of_nonneg_left o₁ (sub_nonneg.mpr b)
    have w := mul_le_mul_of_nonneg_left p₁ (sub_nonneg.mpr a)
    unfold inputDiagonal at y w ⊢
    linarith only [eq,y,w,c,mul_nonneg t.le e0]
  · linarith only [eq,f,mul_le_mul_of_nonneg_left e t.le,
      mul_le_mul_of_nonneg_left o₂ (sub_nonneg.mpr b),mul_le_mul_of_nonneg_left p₂ (sub_nonneg.mpr a)]

def localPoint (k i : ℕ) (t : ℝ) := ((i:ℝ)+t)/k
def onCell (k i : ℕ) (x : ℝ) := x*k-i

theorem local_mark (g : 0 < k) (i : ℕ) {z : ℝ} (j : UnitPt z) :
    mark k i ≤ localPoint k i z ∧ localPoint k i z ≤ mark k (i+1) := by
  have t : (0:ℝ) < k := by exact_mod_cast g
  unfold localPoint mark
  rw [Nat.cast_add_one]
  exact ⟨div_le_div_of_nonneg_right (by linarith [j.1]) t.le,
    div_le_div_of_nonneg_right (by linarith [j.2]) t.le⟩

theorem locate (g : 0 < k) (h : UnitPt x) :
    leftIndex k x < k ∧ UnitPt (onCell k (leftIndex k x) x) := by
  have v : (0:ℝ) < k := by exact_mod_cast g
  have w := cell_at g h
  have p := w.lo
  have c := w.hi
  have b := w.right.1.2
  rw [leftNode,div_le_iff₀ v] at p
  rw [rightNode,le_div_iff₀ v] at c
  rw [rightNode,div_le_iff₀ v,one_mul] at b
  unfold onCell
  exact ⟨by exact_mod_cast b,by constructor <;> linarith⟩

end CommonBounds
