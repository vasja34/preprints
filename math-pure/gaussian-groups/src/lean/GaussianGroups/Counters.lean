module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace GaussianGroups

variable {ι : Type*} [Fintype ι]

def active (u : ι → ℝ) := Finset.univ.filter (fun i => 0 < u i)
def above (u : ι → ℝ) (t : ℝ) := Finset.univ.filter (fun i => t ≤ u i)
def trim (u : ι → ℝ) (t : ℝ) (i : ι) := max (u i-t) 0

theorem active_iff (u : ι → ℝ) (i : ι) :
    i ∈ active u ↔ 0 < u i := by simp [active]

theorem above_iff (u : ι → ℝ) (t : ℝ) (i : ι) :
    i ∈ above u t ↔ t ≤ u i := by simp [above]

omit [Fintype ι] in
theorem trim_bounds {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    0 ≤ trim u t i ∧ trim u t i ≤ u i ∧ u i ≤ t + trim u t i := by
  unfold trim
  exact ⟨le_max_right _ _,max_le (sub_le_self _ ht) (hu i),
    by linarith [le_max_left (u i-t) 0]⟩

theorem threshold_covered {q : ℕ} (hq : 0 < q) (u : ι → ℝ) {s : Finset ι}
    (hs : q ≤ s.card) :
    ∃ j ∈ s, q ≤ (above u (u j)).card := by
  obtain ⟨j,hj,low⟩ := Finset.exists_min_image s u
    (Finset.card_pos.mp (hq.trans_le hs))
  refine ⟨j,hj,hs.trans (Finset.card_le_card ?_)⟩
  exact fun i hi => (above_iff _ _ _).mpr (low i hi)

/-- The q-th largest positive counter, taking zero if there are too few. -/
theorem select_threshold {q : ℕ} (hq : 0 < q) (u : ι → ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ (active (trim u t)).card < q ∧
      (t = 0 ∨ q ≤ (above u t).card) := by
  by_cases small : (active u).card < q
  · refine ⟨0,le_rfl,lt_of_le_of_lt (Finset.card_le_card ?_) small,.inl rfl⟩
    intro i hi
    rw [active_iff] at hi ⊢
    simpa [trim] using hi
  let choices := (active u).filter (fun i => q ≤ (above u (u i)).card)
  obtain ⟨j,hj,eligible⟩ := threshold_covered hq u (le_of_not_gt small)
  have hc : choices.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,eligible⟩⟩
  obtain ⟨i,hi,top⟩ := Finset.exists_max_image choices u hc
  obtain ⟨hpos,hpay⟩ := Finset.mem_filter.mp hi
  have ui := (active_iff u i).mp hpos
  refine ⟨u i,ui.le,?_,.inr hpay⟩
  by_contra! fail
  obtain ⟨k,hk,hqk⟩ := threshold_covered hq u fail
  have lt : u i < u k := by
    rw [active_iff] at hk
    simpa [trim] using hk
  have mem : k ∈ choices := Finset.mem_filter.mpr
    ⟨(active_iff u k).mpr (ui.trans lt),hqk⟩
  exact (top k mem).not_gt lt

theorem trim_budget {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {q : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (cover : t = 0 ∨ q ≤ (above u t).card) :
    (q:ℝ)*t + ∑ i, trim u t i ≤ ∑ i, u i := by
  rcases cover with rfl|h
  · rw [mul_zero,zero_add]
    exact Finset.sum_le_sum (fun i _ => (trim_bounds hu le_rfl i).2.1)
  rw [←le_sub_iff_add_le,←Finset.sum_sub_distrib]
  calc
    _ ≤ ((above u t).card:ℝ)*t := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ht
    _ = ∑ _ ∈ above u t, t := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ above u t, (u i - trim u t i) :=
      Finset.sum_le_sum (fun i hi => by
        have g := (above_iff u t i).mp hi
        rw [trim,max_eq_left (sub_nonneg.mpr g)]
        linarith)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => sub_nonneg.mpr (trim_bounds hu ht i).2.1)

variable [DecidableEq ι]

theorem merge_size {u v : ι → ℝ} {q h : ℕ} (hu : (active u).card < q)
    (hv : (active v).card < q) (room : 2*(q-1) ≤ h) :
    (active u ∪ active v).card ≤ h := by
  have s := Finset.card_union_le (active u) (active v)
  omega

/-- A retained vector has few positive entries and is paid for by its block mass. -/
structure Paid (q : ℕ) (m : ι → ℝ) (c : ℝ) (u : ι → ℝ) : Prop where
  base : 0 ≤ c
  positive : ∀ i, 0 ≤ u i
  dominated : ∀ i, u i ≤ m i
  size : (active u).card < q
  cost : q*c + ∑ i, u i ≤ ∑ i, m i

omit [DecidableEq ι] in
theorem merge_paid {m n u v : ι → ℝ} {q : ℕ} {c d t : ℝ}
    (A : Paid q m c u) (B : Paid q n d v) (ht : 0 ≤ t)
    (few : (active (trim (u+v) t)).card < q)
    (enough : t = 0 ∨ q ≤ (above (u+v) t).card) :
    Paid q (m+n) (c+d+t) (trim (u+v) t) := by
  have h : ∀ i, 0 ≤ (u+v) i := fun i => add_nonneg (A.positive i) (B.positive i)
  refine ⟨add_nonneg (add_nonneg A.base B.base) ht,
    fun i => (trim_bounds h ht i).1,
    fun i => (trim_bounds h ht i).2.1.trans (add_le_add (A.dominated i) (B.dominated i)),
    few,?_⟩
  have pay := trim_budget h ht enough
  simp only [Pi.add_apply,Finset.sum_add_distrib] at pay ⊢
  linarith [A.cost,B.cost]

end GaussianGroups
