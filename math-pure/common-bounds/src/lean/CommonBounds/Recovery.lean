module

public import CommonBounds.Resampling

/-! # Bounds for the surface obtained using fixed or two-batch data -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {k : ℕ} {q d v : ℝ → ℝ} {ε x y : ℝ}

def recover (k : ℕ) (d : ℝ → ℝ) := gridEstimate k (k^2) (nodeTable k d)
def recoverTwice (k : ℕ) (d : ℝ → ℝ) (ε : ℝ) := recover (k^2) (resampled k d ε)

theorem fixed_upper (h : Tent q) (r : Readings k q d ε) (p : 0 < k) (i : UnitPt x) (j : UnitPt y) :
    |recover k d x y - commonBound q x y| ≤ ε+5/(4*k) := by
  obtain ⟨u,l⟩ := ceiling_rate h r p (pow_pos p 2)
  have a := u i j
  have b := l i j
  unfold addOffset at a b
  rw [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg k)] at b
  have z : 1/(2*(k:ℝ))+3/(4*k) = 5/(4*k) := by
    have : (0:ℝ) < k := by exact_mod_cast p
    field_simp
    ring
  rw [abs_le]
  unfold recover
  constructor <;> linarith only [a,b,z,show 0 ≤ 3/(4*(k:ℝ)) by positivity]

theorem two_batch_upper (h : Tent q) (z : TwoBatches k q d ε) (p : 0 < k) :
    k+1+∑ i ∈ Finset.range k, insertions k d ε i ≤ 5*k+1 ∧
    ∀ ⦃x y⦄, UnitPt x → UnitPt y →
      |recoverTwice k d ε x y - commonBound q x y| ≤ 3*ε+3/(2*(k:ℝ)^2) := by
  refine ⟨z.first.batch_budget h,?_⟩
  intro a b i j
  have v := fixed_upper h (z.dense h p) (pow_pos p 2) i j
  rw [Nat.cast_pow] at v
  refine v.trans (le_of_eq ?_)
  have : (0:ℝ) < k := by exact_mod_cast p
  field_simp
  ring

/-- Changing any unused values of a data extension leaves the entire answer unchanged. -/
theorem recover_local (e : ∀ ⦃t⦄, Node k t → d t = v t) : recover k d = recover k v := by
  suffices nodeTable k d = nodeTable k v by rw [recover,recover,this]
  funext a b
  unfold nodeTable nodeEntry deficitScan
  congr 3
  exact Set.image_congr fun _ h => congrArg (_ - ·) (e h.1)

theorem allocation_local (ε : ℝ) (g : 0 < k) (e : ∀ ⦃t⦄, Node k t → d t = v t) :
    pieces k d ε = pieces k v ε := by
  have z : padded k d = padded k v := by
    funext j
    cases j with
    | zero => rfl
    | succ i =>
      by_cases l : i < k
      · simp only [padded,l,ite_true,e (mark_node g l),e (mark_node g l.le)]
      · simp only [padded,l,ite_false]
  funext i
  unfold pieces insertions safeWidth outerWidth
  rw [z]

theorem recovery_local (g : 0 < k) (e : ∀ ⦃t⦄, Node k t → d t = v t)
    (l : ∀ ⦃i⦄, i < k → ∀ ⦃t⦄, Node (pieces k d ε i) t → d (localPoint k i t) = v (localPoint k i t)) :
    recoverTwice k d ε = recoverTwice k v ε := by
  apply recover_local
  intro x j
  obtain ⟨u,h⟩ := locate g j.1
  have s := cell_at (show 0 < pieces k d ε (leftIndex k x) by unfold pieces; omega) h
  unfold resampled inCell blend
  simp only [← allocation_local ε g e,l u s.left,l u s.right]

end CommonBounds
