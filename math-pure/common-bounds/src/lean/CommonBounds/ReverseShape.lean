module

public import CommonBounds.Attainable

/-! # Reverse affine sections on an arbitrary finite square -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {d k p : ℝ → ℝ} {R x y : ℝ}

theorem reverse_shape (l : Smooth R d (fun t => 2*k t)) (s : Smooth R k p)
    (i : ∀ ⦃t⦄, 0 < t → t < R → 0 ≤ p t)
    (m : ∀ ⦃x y⦄, 0 < x → x ≤ y → y < R → p x ≤ p y) :
    Separate 0 R (backwardSheet d k) := by
  let b := 1-k R
  let c := R-d R-2*b*R
  let D (t : ℝ) := d t+2*b*t+c
  let K (t : ℝ) := k t+b
  have z : ReverseProfile R D K p := by
    refine ⟨by unfold D c; ring,by unfold K b; linarith,⟨?_,?_⟩,⟨?_,?_⟩,@i,@m⟩
    · exact (l.1.add (continuous_const.mul continuous_id')).add continuous_const
    · intro t h j
      convert ((l.2 h j).add ((hasDerivAt_id' t).const_mul (2*b))).add_const c using 1
      unfold K
      ring
    · exact s.1.add continuous_const
    · intro t h j
      exact (s.2 h j).add_const b
  have a (u v : ℝ) : backwardSheet D K u v = backwardSheet d k u v+b*(u+v)+c := by
    unfold backwardSheet D K
    split <;> ring
  constructor
  · intro t t0 tR u v w u0 uv vw wR
    have step := z.bends.1 t0 tR u0 uv vw wR
    simp only [Chord,a] at step ⊢
    linarith only [step]
  intro t t0 tR u v w u0 uv vw wR
  have step := z.bends.2 t0 tR u0 uv vw wR
  simp only [Chord,a] at step ⊢
  linarith only [step]

theorem scaled_shape {J : Sheet} {h : ℝ} (p : 0 < h) (m : Separate 0 (1/h) J) :
    Separate 0 1 (fun x y => h*J (x/h) (y/h)) := by
  have row {f : ℝ → ℝ} (l : Bends 0 (1/h) f) : Bends 0 1 (fun x => h*f (x/h)) := by
    intro u v w u0 uv vw w1
    have d := l (div_nonneg u0 p.le) (div_le_div_of_nonneg_right uv p.le)
      (div_le_div_of_nonneg_right vw p.le) (div_le_div_of_nonneg_right w1 p.le)
    rw [Chord,← sub_div,← sub_div,← sub_div] at d
    field_simp at d
    unfold Chord
    linarith only [mul_le_mul_of_nonneg_left d p.le]
  exact ⟨fun _ i e => row (m.1 (div_nonneg i p.le) (div_le_div_of_nonneg_right e p.le)),
    fun _ i e => row (m.2 (div_nonneg i p.le) (div_le_div_of_nonneg_right e p.le))⟩

end CommonBounds
