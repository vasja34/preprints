module
public import Calibration.Core
@[expose] public section
noncomputable section
namespace Calibration

def node (a : ℝ) (i : ℕ) := Int.fract (i * a)

def steps (a : ℝ) (i : ℕ) := ⌊node a i + a⌋₊

def units (x : ℝ) (k : ℕ) := (List.range k).map fun (j : ℕ) => (x + j, (1:ℝ))

def walk (a : ℝ) : ℕ → List (ℝ × ℝ)
  | 0 => [(0,1)]
  | i+1 => walk a i ++ ((node a i,a) :: units (node a (i+1)) (steps a i))

theorem node_next {a : ℝ} (ha : 1 < a) (i : ℕ) :
    node a (i+1) + steps a i = node a i + a := by
  have h : 0 ≤ node a i + a := add_nonneg (Int.fract_nonneg _) (by linarith)
  have h' : node a (i+1) = Int.fract (node a i + a) := by
    unfold node
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    conv_rhs => arg 1; arg 1; rw [Int.fract]
    rw [sub_add_eq_add_sub, Int.fract_sub_intCast]
  rw [h', steps, Int.fract, ← Int.natCast_floor_eq_floor h, Int.cast_natCast, sub_add_cancel]

theorem step_cap {a : ℝ} {K : ℕ} (hk : a ≤ (K:ℝ)) (i : ℕ) :
    steps a i ≤ K := by
  have h : node a i + a < ((K+1:ℕ):ℝ) := by
    push_cast
    exact add_comm (node a i) a ▸ by linarith [show node a i < 1 from Int.fract_lt_one _]
  exact Nat.le_of_lt_succ (by
    by_cases hh : 0 ≤ node a i + a
    · exact (Nat.floor_lt hh).mpr h
    · simp [steps, Nat.floor_of_nonpos (le_of_not_ge hh)])

theorem walk_length {a : ℝ} {K : ℕ} (hk : a ≤ (K:ℝ)) (i : ℕ) :
    (walk a i).length ≤ 1 + (K+1)*i := by
  induction i with
  | zero => simp [walk]
  | succ i ih =>
    simp only [walk,List.length_append,List.length_cons,units,List.length_map,List.length_range,
      Nat.mul_succ]
    have := step_cap hk i
    omega

theorem walk_legal {a : ℝ} (ha : 1 < a) (i : ℕ) :
    ∀ u ∈ walk a i, legal a u := by
  induction i with
  | zero =>
    intro u hu
    simp [walk] at hu
    subst u
    simp [legal,show 0 ≤ a by linarith]
  | succ i ih =>
    intro u hu
    rw [walk,List.mem_append,List.mem_cons] at hu
    have hi : node a i < 1 := Int.fract_lt_one _
    rcases hu with h|rfl|h
    · exact ih _ h
    · exact ⟨Int.fract_nonneg _,add_le_add_left hi.le _, Or.inr rfl⟩
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      have ht : (j:ℝ) + 1 ≤ steps a i := by exact_mod_cast List.mem_range.mp hj
      exact ⟨add_nonneg (Int.fract_nonneg _) (by positivity), by dsimp; linarith [node_next ha i],
        Or.inl rfl⟩

theorem unit_chain {x e : ℝ} {C : ℝ → ℝ} {k : ℕ} (h : passes C e (units x k)) :
    |defect C (x+k) - defect C x| ≤ k * e := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [units,List.range_succ,List.map_append,List.map_singleton] at h
    have hu := h (x+k,1) (by simp)
    have hv := ih (fun u hm => h u (List.mem_append_left _ hm))
    dsimp at hu
    push_cast
    rw [← add_assoc]
    exact (abs_sub_le _ (defect C (x+k)) _).trans (by linarith)

theorem walk_error {a e : ℝ} {C : ℝ → ℝ} {K : ℕ} (ha : 1 < a) (hk : a ≤ (K:ℝ))
    (he : 0 ≤ e) (i : ℕ) (h : passes C e (walk a i)) :
    |defect C 1| ≤ e ∧ ∀ j ≤ i, |defect C (node a j)| ≤ ((K:ℝ)+1)*j*e := by
  induction i with
  | zero =>
    have h1 := h (0,1) (by simp [walk])
    constructor
    · simpa [defect] using h1
    · simp [node,defect]
  | succ i ih =>
    rw [walk] at h
    obtain ⟨h1,hj⟩ := ih (fun u hu => h u (List.mem_append_left _ hu))
    refine ⟨h1, fun j hij => ?_⟩
    rcases Nat.eq_or_lt_of_le hij with rfl|hlt
    · have hf := h (node a i,a) (by simp)
      dsimp at hf
      have hb := unit_chain (x := node a (i+1)) (k := steps a i) (C := C) (e := e)
        (fun u hu => h u (List.mem_append_right _ (List.mem_cons_of_mem _ hu)))
      rw [node_next ha i] at hb
      have hs : (steps a i:ℝ) ≤ K := by exact_mod_cast step_cap hk i
      push_cast
      have hb' := abs_le.mp (hb.trans (mul_le_mul_of_nonneg_right hs he))
      rw [abs_le] at hf ⊢
      constructor <;> linarith [(abs_le.mp (hj i le_rfl)).1,(abs_le.mp (hj i le_rfl)).2]
    · exact hj _ (Nat.le_of_lt_succ hlt)

end Calibration
