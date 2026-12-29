module

public import CommonBounds.Certificate

/-! # Secant bounds available before the second batch -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {a b x y : ℝ} {k i : ℕ} {q : ℝ → ℝ}

def betweenSlope (f : ℝ → ℝ) (x y : ℝ) := (f y-f x)/(y-x)
def mark (k i : ℕ) : ℝ := (i:ℝ)/k
def padded (k : ℕ) (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => if j < k then k*(f (mark k (j+1))-f (mark k j)) else 2

def outerWidth (k : ℕ) (f : ℝ → ℝ) (i : ℕ) := padded k f (i+2)-padded k f i

theorem Tent.next_secant (h : Tent q) (l : 0 ≤ a) (s : a < x) (t : x < y) (r : y ≤ 1) :
    betweenSlope (inputDiagonal q) a x ≤ betweenSlope (inputDiagonal q) x y := by
  unfold betweenSlope inputDiagonal
  rw [div_le_div_iff₀ (sub_pos.mpr s) (sub_pos.mpr t)]
  have z := h.bend l s.le t.le r
  unfold Chord at z
  linarith only [z]

theorem Tent.ordered_secants (h : Tent q) (l : 0 ≤ a) (s : a < b) (u : b ≤ x)
    (t : x < y) (r : y ≤ 1) :
    betweenSlope (inputDiagonal q) a b ≤ betweenSlope (inputDiagonal q) x y := by
  rcases u.eq_or_lt with e|e
  · subst b
    exact h.next_secant l s t r
  exact (h.next_secant l s e (t.le.trans r)).trans (h.next_secant (l.trans s.le) e t r)

theorem mark_node (g : 0 < k) (u : i ≤ k) : Node k (mark k i) := by
  have p : (0:ℝ) < k := by exact_mod_cast g
  unfold mark
  exact ⟨⟨by positivity,(div_le_iff₀ p).mpr (by rw [one_mul]; exact_mod_cast u)⟩,
    i,div_mul_cancel₀ _ p.ne'⟩

theorem mark_step (k i : ℕ) : mark k (i+1)-mark k i = 1/k := by
  unfold mark
  rw [Nat.cast_add_one,← sub_div]
  ring

theorem mark_strict (g : 0 < k) (i : ℕ) : mark k i < mark k (i+1) := by
  rw [← sub_pos,mark_step k]
  positivity

theorem padded_eq (f : ℝ → ℝ) (u : i < k) :
    padded k f (i+1) = betweenSlope f (mark k i) (mark k (i+1)) := by
  rw [padded,ite_eq_left u,betweenSlope,mark_step k]
  simp [div_eq_mul_inv,mul_comm]

theorem Tent.secant_domain (h : Tent q) (l : 0 ≤ x) (m : x < y) (r : y ≤ 1) :
    0 ≤ betweenSlope (inputDiagonal q) x y ∧ betweenSlope (inputDiagonal q) x y ≤ 2 := by
  obtain ⟨u,v⟩ := h.bounds l m.le r
  unfold betweenSlope inputDiagonal
  rw [le_div_iff₀ (sub_pos.mpr m),div_le_iff₀ (sub_pos.mpr m)]
  constructor <;> linarith

theorem Tent.padded_domain (h : Tent q) (k i : ℕ) :
    0 ≤ padded k (inputDiagonal q) i ∧ padded k (inputDiagonal q) i ≤ 2 := by
  cases i with
  | zero => norm_num [padded]
  | succ i =>
    by_cases z : i < k
    · have p : 0 < k := by omega
      rw [padded_eq _ z]
      exact h.secant_domain (mark_node p z.le).1.1 (mark_strict p i) (mark_node p z).1.2
    · norm_num [padded,z]

theorem Tent.secant_band (h : Tent q) (u : i < k) (l : mark k i ≤ x) (s : x < y)
    (r : y ≤ mark k (i+1)) :
    padded k (inputDiagonal q) i ≤ betweenSlope (inputDiagonal q) x y ∧
    betweenSlope (inputDiagonal q) x y ≤ padded k (inputDiagonal q) (i+2) := by
  have p : 0 < k := by omega
  have a := (mark_node p u.le).1.1.trans l
  have b := r.trans (mark_node p u).1.2
  constructor
  · cases i with
    | zero => exact (h.secant_domain a s b).1
    | succ i =>
      rw [padded_eq _ (show i < k by omega)]
      exact h.ordered_secants (mark_node p (by omega : i ≤ k)).1.1 (mark_strict p i) l s b
  · by_cases z : i+1 < k
    · rw [padded_eq _ z]
      exact h.ordered_secants a s r (mark_strict p (i+1)) (mark_node p z).1.2
    · rw [padded,ite_eq_right z]
      exact (h.secant_domain a s b).2

theorem Tent.width_nonneg (h : Tent q) (u : i < k) : 0 ≤ outerWidth k (inputDiagonal q) i := by
  have z := h.secant_band u le_rfl (mark_strict (by omega) i) le_rfl
  exact sub_nonneg.mpr (z.1.trans z.2)

theorem Tent.total_width (h : Tent q) (k : ℕ) :
    ∑ i ∈ Finset.range k, outerWidth k (inputDiagonal q) i ≤ 4 := by
  let p := padded k (inputDiagonal q)
  have e : ∀ i, outerWidth k (inputDiagonal q) i = p (i+1+1)+p (i+1)-(p (i+1)+p i) :=
    fun i => by unfold outerWidth p; ring
  simp_rw [e]
  rw [Finset.sum_range_sub (fun i => p (i+1)+p i)]
  unfold p
  linarith only [(h.padded_domain k (k+1)).2,(h.padded_domain k k).2,
    (h.padded_domain k (0+1)).1,(h.padded_domain k 0).1]

end CommonBounds
