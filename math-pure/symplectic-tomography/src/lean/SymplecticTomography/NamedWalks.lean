import SymplecticTomography.SignedAxes

/-! Making labels from the hidden columns. A negative step takes the unique
opposite *in the chosen flat*. No global inverse or associativity is used. -/
noncomputable section
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open scoped NNReal Matrix
namespace SymplecticTomography.SignedAxes

variable {X α : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]
    [Fintype α] [DecidableEq α] (F : SignedAxes α X)

def point (x : α → ℝ) := F.embed (WithLp.toLp 2 x)

theorem point_pair (x y : α → ℝ) :
    conePairing (F.point x) (F.point y) = x ⬝ᵥ y :=
  F.pairing _ _

theorem point_zero : F.point 0 = 0 := F.origin

theorem point_add (x y : α → ℝ) : F.point (x+y) = F.point x ⊞₂ F.point y :=
  (F.operations (WithLp.toLp 2 x) (WithLp.toLp 2 y)).1

theorem point_stretch (x : α → ℝ) (r : ℝ≥0) :
    F.point ((r : ℝ) • x) = r • F.point x :=
  (F.operations (WithLp.toLp 2 x) 0).2.2 r

theorem point_injective : Function.Injective F.point := by
  intro x y h
  exact congrArg (fun z : EuclideanSpace ℝ α => z.ofLp) (F.isometry.injective h)

theorem opposite_iff (x : α → ℝ) (z : X) :
    z ∈ Set.range F.point ∧ F.point x ⊞₂ z = 0 ↔ z = F.point (-x) := by
  constructor
  · rintro ⟨⟨y,rfl⟩,h⟩
    rw [← F.point_add, ← F.point_zero] at h
    exact congrArg F.point (eq_neg_of_add_eq_zero_right (F.point_injective h))
  · rintro rfl
    exact ⟨Set.mem_range_self _, by rw [← F.point_add, add_neg_cancel, F.point_zero]⟩

/-- Return zero if no opposite in the chosen flat exists. -/
def partner (z : X) : X := by
  classical
  exact if h : ∃ w, w ∈ Set.range F.point ∧ z ⊞₂ w = 0 then h.choose else 0

theorem partner_point (x : α → ℝ) : F.partner (F.point x) = F.point (-x) := by
  have h : ∃ w, w ∈ Set.range F.point ∧ F.point x ⊞₂ w = 0 :=
    ⟨_, (F.opposite_iff x _).mpr rfl⟩
  rw [partner, dite_eq_left h]
  exact (F.opposite_iff x _).mp h.choose_spec

def scale (r : ℝ) (z : X) :=
  if 0 ≤ r then r.toNNReal • z else (-r).toNNReal • F.partner z

theorem scale_point (x : α → ℝ) (r : ℝ) :
    F.scale r (F.point x) = F.point (r • x) := by
  unfold scale
  split_ifs with h
  · rw [← F.point_stretch, Real.coe_toNNReal _ h]
  · rw [F.partner_point, ← F.point_stretch, Real.coe_toNNReal _ (neg_nonneg.mpr (not_le.mp h).le)]
    simp

def walk (columns : α → X) (v : α → ℝ) : List α → X
  | [] => 0
  | j :: l => walk columns v l ⊞₂ F.scale (v j) (columns j)

/-- A column is itself a marked filtration. -/
def columns (T : Matrix α α ℝ) (j : α) := F.point (fun i => T i j)

theorem walk_point (T : Matrix α α ℝ) (v : α → ℝ) (l : List α) (hl : l.Nodup) :
    F.walk (F.columns T) v l = F.point (fun i => ∑ j ∈ l.toFinset, T i j * v j) := by
  induction l with
  | nil =>
    simp only [walk, List.toFinset_nil, Finset.sum_empty]
    exact F.point_zero.symm
  | cons j l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
    rw [walk, ih hl, columns, F.scale_point, ← F.point_add, List.toFinset_cons]
    apply congrArg F.point
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_insert (show j ∉ l.toFinset by simpa using hn)]
    ring

/-- Fixed evaluation order for arbitrary names, independent of the hidden frame. -/
def name (z : α → X) (v : α → ℝ) := F.walk z v Finset.univ.toList

theorem name_columns (T : Matrix α α ℝ) (v : α → ℝ) :
    F.name (F.columns T) v = F.point (T *ᵥ v) := by
  rw [name, F.walk_point T v Finset.univ.toList (Finset.nodup_toList _), Finset.toList_toFinset]
  rfl

def table (z : α → X) : Matrix α α ℝ := Matrix.of fun i j => conePairing (z i) (z j)
theorem table_columns (T : Matrix α α ℝ) :
    table (F.columns T) = T.transpose * T := by
  ext i j
  exact F.point_pair _ _

end SymplecticTomography.SignedAxes
