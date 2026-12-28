module

public import DimensionTables.Chain

@[expose] public section
noncomputable section
namespace DimensionTables

variable {ι : Type*} [DecidableEq ι]

/-- Diminishing returns follows from the usual pair of subsets inequality. -/
theorem diminishing {v : Finset ι → ℝ} (inc : Monotone v)
    (subm : ∀ S T, v (S ∪ T) + v (S ∩ T) ≤ v S + v T)
    {S T : Finset ι} (h : S ⊆ T) (i : ι) : gain v T i ≤ gain v S i := by
  have h1 : insert i S ∪ T = insert i T := by
    ext j
    have hj : j ∈ S → j ∈ T := fun hj => h hj
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto
  have h2 : S ⊆ insert i S ∩ T := by
    intro j hj
    exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hj,h hj⟩
  have a := subm (insert i S) T
  rw [h1] at a
  unfold gain
  linarith [inc h2]

def fraction (v : Finset ι → ℝ) (D : Plan ι) (i : ι) :=
  1 - pay D (fun T => gain v T i) / v {i}

variable {v : Finset ι → ℝ} {p : ι → ℝ} {B : ℝ} {D : Plan ι}

theorem transfer_at (H : Table v p B) (h : Suffix v p B ∅ 0 D) (i : ι) :
    transfer (1-p i/v {i}) ≤ fraction v D i := by
  rw [← residual_fraction (H.pos i) (H.nonneg i), fraction]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (h.residual i) (H.pos i).le) _

theorem loss_at (H : Table v p B) (h : Suffix v p B ∅ 0 D) (i : ι) :
    (1-p i/v {i}) - fraction v D i ≤ Real.exp (-1) := by
  have l := transfer_at H h i
  rw [transfer,sub_sub_cancel] at l
  linarith [worst_loss (div_nonneg (H.nonneg i) (H.pos i).le)]

variable [Fintype ι]

/-- A single finite schedule works at every coordinate. The input is the
    full subset converse, not a previously supplied feasible schedule. -/
theorem common_disclosure (H : Table v p B) :
    ∃ D : Plan ι, D.length ≤ Fintype.card ι + 1 ∧
    (∀ w ∈ D, 0 ≤ w.2) ∧ (D.Pairwise fun a b => a.1 ⊆ b.1) ∧
    pay D (fun _ => 1) = 1 ∧ pay D v ≤ B ∧
    ∀ i, transfer (1-p i / v {i}) ≤ fraction v D i ∧
      (1-p i / v {i}) - fraction v D i ≤ Real.exp (-1) := by
  obtain ⟨D,len,h⟩ := greedy_suffix (S := ∅) (t := 0) H (Fintype.card ι)
    (by simp) le_rfl zero_le_one (fun i => by simpa using H.nonneg i)
  refine ⟨D,len,fun w hw => (h.admissible w hw).2,h.ordered,?_,?_,
    fun i => ⟨transfer_at H h i, loss_at H h i⟩⟩
  · simpa using h.duration
  · simpa using h.cost

/-- Apply the construction to a common cache residual chosen from all subsets. -/
theorem cache_schedule (normal : v ∅ = 0) (pos : ∀ i, 0 < v {i}) (inc : Monotone v)
    (subm : ∀ S T, v (S ∪ T) + v (S ∩ T) ≤ v S + v T)
    {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1)
    (cover : ∀ S, v S - B ≤ x * ∑ i ∈ S, v {i}) :
    ∃ D : Plan ι, D.length ≤ Fintype.card ι + 1 ∧
      (∀ w ∈ D, 0 ≤ w.2) ∧ (D.Pairwise fun a b => a.1 ⊆ b.1) ∧
      pay D (fun _ => 1) = 1 ∧ pay D v ≤ B ∧
      ∀ i, 1 - fraction v D i ≤ x - x*Real.log x := by
  have H : Table v (fun i => x * v {i}) B := by
    refine ⟨normal,pos,inc,fun _ _ s i => diminishing inc subm s i,
      fun i => mul_nonneg hx (pos i).le,fun i => mul_le_of_le_one_left (pos i).le h1,?_⟩
    intro S
    rw [←Finset.mul_sum]
    linarith [cover S]
  obtain ⟨D,len,w,ord,mass,cost,all⟩ := common_disclosure H
  refine ⟨D,len,w,ord,mass,cost,fun i => ?_⟩
  have h := (all i).1
  rw [mul_div_cancel_right₀ _ (pos i).ne',transfer,sub_sub_cancel] at h
  linarith

omit [DecidableEq ι] in
/-- A weighted coordinate chain rule, with its information increments supplied.
    Each elementary source symbol can be charged to at most h receivers. -/
theorem coordinate_bound {α : Type*} [DecidableEq α]
    (J : Finset α) (answer : ι → Finset α) (u : ι → ℝ) (c : α → ℝ)
    (h : ℕ) (pos : ∀ j ∈ J, 0 ≤ c j)
    (freq : ∀ j ∈ J, (Finset.univ.filter (fun i => j ∈ answer i)).card ≤ h)
    (gain_le : ∀ i, u i ≤ ∑ j ∈ J, if j ∈ answer i then c j else 0) :
    ∑ i, u i ≤ (h:ℝ) * ∑ j ∈ J, c j := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => gain_le i)).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j hj => ?_)
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (freq j hj)) (pos j hj)

end DimensionTables
