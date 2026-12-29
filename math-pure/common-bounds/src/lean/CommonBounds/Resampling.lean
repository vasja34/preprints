module

public import CommonBounds.Subcells

/-! # Exact resampling on a dense grid using two batches -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {q d : ℝ → ℝ} {k i n : ℕ} {x ε : ℝ}

def inCell (k i n : ℕ) (d : ℝ → ℝ) (x : ℝ) :=
  blend n (fun z => d (localPoint k i z)) (onCell k i x)

def resampled (k : ℕ) (d : ℝ → ℝ) (ε x : ℝ) :=
  let i := leftIndex k x
  inCell k i (pieces k d ε i) d x

/-- Endpoints in the second condition are the reused first observations. -/
structure TwoBatches (k : ℕ) (q d : ℝ → ℝ) (ε : ℝ) : Prop where
  first : Readings k q d ε
  refined : ∀ ⦃i⦄, i < k → ∀ ⦃t⦄, Node (pieces k d ε i) t →
    |d (localPoint k i t)-inputDiagonal q (localPoint k i t)| ≤ ε

theorem cell_error (h : Tent q) (z : TwoBatches k q d ε) (f : i < k)
    (w : UnitPt (onCell k i x)) (e : n = pieces k d ε i) :
    |inCell k i n d x-inputDiagonal q x| ≤ ε+(1/(4*(k:ℝ)^2)+2*ε) := by
  have p : 0 < k := by omega
  have g : (0:ℝ) < k := by exact_mod_cast p
  have u : 0 < n := by rw [e,pieces]; omega
  have j : (0:ℝ) < n := by exact_mod_cast u
  let t := onCell k i x
  let a := leftNode n t
  let b := rightNode n t
  have c : Cell n t a b := cell_at u w
  have l := (local_mark p i c.left.1).1
  have r := (local_mark p i c.right.1).2
  have m : localPoint k i a ≤ x := by
    rw [localPoint,div_le_iff₀ g]
    exact le_sub_iff_add_le'.mp c.lo
  have s : x ≤ localPoint k i b := by
    rw [localPoint,le_div_iff₀ g]
    exact sub_le_iff_le_add'.mp c.hi
  have strict : localPoint k i a < localPoint k i b :=
    div_lt_div_of_pos_right (add_lt_add_right c.length _) g
  have o := z.refined f (e ▸ c.left : Node (pieces k d ε i) a)
  have y := z.refined f (e ▸ c.right : Node (pieces k d ε i) b)
  apply h.noisy_segment f l m s r strict o y
  · have v : (b-a)*inCell k i n d x =
        (b-t)*d (localPoint k i a)+(t-a)*d (localPoint k i b) :=
      blend_eq u w (fun z => d (localPoint k i z))
    apply mul_left_cancel₀ g.ne'
    unfold localPoint
    unfold t onCell localPoint at v
    simp only [mul_add,mul_sub,← mul_assoc,mul_div_cancel₀ _ g.ne']
    linarith only [v]
  · apply le_trans _ (z.first.piece_scale h f)
    rw [← e]
    have m₁ : localPoint k i b-localPoint k i a = 1/(k*n:ℝ) := by
      unfold localPoint
      field_simp
      linarith only [c.len]
    rw [m₁]
    exact le_of_eq (by ring)

theorem TwoBatches.accurate (z : TwoBatches k q d ε) (h : Tent q) (g : 0 < k) (w : UnitPt x) :
    |resampled k d ε x-inputDiagonal q x| ≤ 1/(4*(k:ℝ)^2)+3*ε := by
  obtain ⟨a,b⟩ := locate g w
  exact (cell_error h z a b rfl).trans (by linarith)

theorem TwoBatches.dense (z : TwoBatches k q d ε) (h : Tent q) (g : 0 < k) :
    Readings (k^2) q (resampled k d ε) (1/(4*(k:ℝ)^2)+3*ε) := by
  have p := z.first.1
  refine ⟨by positivity,?_⟩
  intro t i
  obtain ⟨a,b⟩ := abs_le.mp (z.accurate h g i.1)
  constructor <;> linarith

end CommonBounds
