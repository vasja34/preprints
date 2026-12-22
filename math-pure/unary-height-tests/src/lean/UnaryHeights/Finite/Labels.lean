module

public import UnaryHeights.Finite.Translation
public import UnaryHeights.Comparison.Scale

@[expose] public section

/-! Loss of addresses. We permute two names on one table. We do not assert
the existence of different arithmetic systems realizing the permuted table. -/

noncomputable section
namespace HeightTest.Level
open ArithmeticProofFramework RankComparison

variable {i : Type} [Fintype i]

def rename (s : Label → Label) : {j : Type} → [Fintype j] → Formula j → Formula j
  | _, _, .gen a => .gen (s a)
  | _, _, @SubmoduleEval.bot _ _ _ j f => letI := f; .bot j
  | _, _, @SubmoduleEval.inf _ _ _ _ f x y =>
    letI := f; (rename s x).inf (rename s y)
  | _, _, @SubmoduleEval.sup _ _ _ _ f x y =>
    letI := f; (rename s x).sup (rename s y)
  | _, _, @SubmoduleEval.map _ _ _ _ _ f g t x =>
    letI := f; letI := g; (rename s x).map t
  | _, _, @SubmoduleEval.comap _ _ _ _ _ f g t x =>
    letI := f; letI := g; (rename s x).comap t

theorem twice {s : Label → Label} (h : Function.Involutive s) (e : Formula i) :
    rename s (rename s e) = e := by
  induction e <;> simp_all only [rename, h _]

theorem forget {s : Label → Label} (h : Function.Involutive s)
    (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n : ℕ) (i : Type) [Fintype i] :
    Set.range (fun e : Formula i => weight A p n (rename s e)) =
    Set.range (fun e : Formula i => weight A p n e) := by
  ext x
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨rename s e, by simp only [twice h]⟩

abbrev markedLabel (r : ℚ) : Label := (⟨RankComparison.path, valid⟩, (r : ℝ))
def probe (r : ℚ) : Unary := .seed 1 (.gen (markedLabel r))

theorem probe_height (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (r : ℚ) :
    (probe r).height A p = num A (gauge r) - 1 := by
  simp only [probe, Word.closed_form, Fintype.card_unit, Nat.cast_one, one_mul]
  rfl

theorem probe_weight (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (r : ℚ) :
    weight A p 1 (.gen (markedLabel r)) = num A (gauge r) := by
  have m : Represents 1 (.gen (markedLabel r)) (probe r) :=
    fun D l => named_lift D l 1 (markedLabel r)
  rw [weight_height A p 1 m, probe_height, Fintype.card_unit, Nat.cast_one, mul_one,
    sub_add_cancel]

theorem mesh_cell {x : ℝ} {k : ℕ} (h : 0 < k)
    (lo : -(1 : ℝ) / k < x) (hi : x < 0) (j : ℤ) :
    (j : ℝ) / k < x ↔ j < 0 := by
  have t : (0 : ℝ) < k := by exact_mod_cast h
  constructor
  · intro z
    have a : (j : ℝ) < 0 := by simpa using (div_lt_iff₀ t).mp (z.trans hi)
    exact_mod_cast a
  · intro z
    have a : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    exact (div_le_div_of_nonneg_right a t.le).trans_lt lo

/-- Different named weights even when the entire integer grid of one fixed
mesh gives identical answers for these two terms in every system. -/
theorem close_labels (k : ℕ) (hk : 0 < k) :
    ∃ r s : ℚ, ∀ (A : ArithmeticGaussianGeometry) (p : Nat.Primes),
      weight A p 1 (.gen (markedLabel r)) < weight A p 1 (.gen (markedLabel s)) ∧
      -(1 : ℝ) / k < (probe r).height A p ∧
      (probe r).height A p < (probe s).height A p ∧
      (probe s).height A p < 0 ∧
      ∀ j : ℤ, 0 < (question k (probe r) j).height A p ↔
        0 < (question k (probe s) j).height A p := by
  have t : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let d : ℝ := 1 / (k : ℝ)
  have pos : 0 < d := by unfold d; positivity
  have le : d ≤ 1 := one_div_le_one_div_of_le zero_lt_one t |>.trans (by simp)
  obtain ⟨r,h⟩ := between (x := 1-d) (y := 1-d/2) (by linarith) (by linarith) (by linarith)
  obtain ⟨s,g⟩ := between (x := 1-d/2) (y := 1) (by linarith) (by linarith) le_rfl
  refine ⟨r, s, ?_⟩
  intro A p
  rw [probe_weight, probe_weight]
  obtain ⟨l,u⟩ := h A
  obtain ⟨m,v⟩ := g A
  have z : -(1 : ℝ) / k = -d := neg_div _ _
  refine ⟨u.trans m, ?_, ?_, ?_, ?_⟩
  · rw [probe_height]
    linarith
  · rw [probe_height, probe_height]
    linarith
  · rw [probe_height]
    linarith
  intro j
  rw [yes, yes, probe_height, probe_height]
  exact (mesh_cell hk (by linarith) (by linarith) j).trans
    (mesh_cell hk (by linarith) (by linarith) j).symm

theorem erased_address :
    ∃ (s : Label → Label) (a : Label), Function.Involutive s ∧
      ∀ (A : ArithmeticGaussianGeometry) (p : Nat.Primes),
        weight A p 1 (.gen a) < weight A p 1 (rename s (.gen a)) := by
  classical
  obtain ⟨r,s,h⟩ := close_labels 1 Nat.one_pos
  refine ⟨Equiv.swap (markedLabel r) (markedLabel s), markedLabel r,
    Equiv.swap_apply_self _ _, ?_⟩
  intro A p
  rw [rename, Equiv.swap_apply_left]
  exact (h A p).1

end HeightTest.Level
