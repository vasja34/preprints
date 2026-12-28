module

public import DimensionTables.Area

@[expose] public section
noncomputable section
namespace DimensionTables

variable {ι : Type*} [DecidableEq ι]

def gain (v : Finset ι → ℝ) (S : Finset ι) (i : ι) := v (insert i S) - v S

/-- Assumptions on the target table and the proposed residuals. -/
structure Table (v : Finset ι → ℝ) (p : ι → ℝ) (B : ℝ) : Prop where
  empty : v ∅ = 0
  pos : ∀ i, 0 < v {i}
  inc : Monotone v
  decrease : ∀ S T : Finset ι, S ⊆ T → ∀ i, gain v T i ≤ gain v S i
  nonneg : ∀ i, 0 ≤ p i
  bound : ∀ i, p i ≤ v {i}
  cuts : ∀ S, v S - ∑ i ∈ S, p i ≤ B

/-- Finite mixture of deterministic disclosures. Zero durations cover ties. -/
abbrev Plan (ι : Type*) := List (Finset ι × ℝ)

def pay (D : Plan ι) (f : Finset ι → ℝ) :=
  (D.map fun w => w.2 * f w.1).sum

omit [DecidableEq ι] in
theorem pay_cons (D : Plan ι) (S : Finset ι) (w : ℝ) (f : Finset ι → ℝ) :
    pay ((S,w)::D) f = w*f S + pay D f := by simp [pay]

/-- Nested support, cost and all residuals for the interval starting at t. -/
structure Suffix (v : Finset ι → ℝ) (p : ι → ℝ) (B : ℝ)
    (S : Finset ι) (t : ℝ) (D : Plan ι) : Prop where
  admissible : ∀ a ∈ D, S ⊆ a.1 ∧ 0 ≤ a.2
  ordered : D.Pairwise fun a b => a.1 ⊆ b.1
  duration : pay D (fun _ => 1) = 1-t
  cost : pay D v ≤ B + (∑ i ∈ S, p i) - t*v S
  residual : ∀ i, pay D (fun T => gain v T i) ≤ reserve (v {i}) (p i) t

variable {v : Finset ι → ℝ} {p : ι → ℝ} {B t : ℝ} {S : Finset ι}

theorem gain_bounds (H : Table v p B) (T : Finset ι) (i : ι) :
    0 ≤ gain v T i ∧ gain v T i ≤ v {i} := by
  refine ⟨sub_nonneg.mpr (H.inc (Finset.subset_insert _ _)), ?_⟩
  have h := H.decrease ∅ T (Finset.empty_subset _) i
  simpa [gain, H.empty] using h

theorem stop_suffix (H : Table v p B) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (he : ∀ i, gain v S i ≤ p i) : Suffix v p B S t [(S,1-t)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [sub_nonneg.mpr ht1]
  · simp
  · simp [pay]
  · simp only [pay, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith [H.cuts S]
  · intro i
    obtain ⟨h1,h2⟩ := gain_bounds H S i
    have r := reserve_step (H.pos i) (H.nonneg i) ht ht1 h1 h2
      (show 1 * gain v S i ≤ p i by simpa using he i)
    rw [reserve_end (H.pos i) (H.bound i)] at r
    simpa [pay] using r

theorem extend_suffix (H : Table v p B) (ht : 0 ≤ t)
    {u : ℝ} (tu : t ≤ u) (ok : ∀ i, u*gain v S i ≤ p i)
    {j : ι} (fresh : j ∉ S) (hit : u*gain v S j = p j)
    {D : Plan ι} (hD : Suffix v p B (insert j S) u D) :
    Suffix v p B S t ((S,u-t)::D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨Finset.Subset.refl _, sub_nonneg.mpr tu⟩
    exact ⟨(Finset.subset_insert j S).trans (hD.admissible a ha).1,
      (hD.admissible a ha).2⟩
  · exact List.pairwise_cons.mpr ⟨fun a ha =>
      (Finset.subset_insert j S).trans (hD.admissible a ha).1, hD.ordered⟩
  · rw [pay_cons, hD.duration]
    ring
  · rw [pay_cons]
    have k := hD.cost
    rw [Finset.sum_insert fresh] at k
    unfold gain at hit
    linarith
  · intro i
    rw [pay_cons]
    obtain ⟨h1,h2⟩ := gain_bounds H S i
    exact (add_le_add le_rfl (hD.residual i)).trans
      (reserve_step (H.pos i) (H.nonneg i) ht tu h1 h2 (ok i))

variable [Fintype ι]

/-- Choose the next change of slope, or certify that the last interval suffices. -/
theorem choose_step (H : Table v p B) (ht : 0 ≤ t)
    (ok : ∀ i, t*gain v S i ≤ p i) :
    (∀ i, gain v S i ≤ p i) ∨
    ∃ j ∉ S, 0 < gain v S j ∧ ∃ u : ℝ, t ≤ u ∧ u ≤ 1 ∧ u*gain v S j = p j ∧
      (∀ i, u*gain v S i ≤ p i) ∧ ∀ i, u*gain v (insert j S) i ≤ p i := by
  by_cases h : ∀ i, gain v S i ≤ p i
  · exact .inl h
  right
  push Not at h
  obtain ⟨a,ha⟩ := h
  let choices := Finset.univ.filter (fun i => 0 < gain v S i)
  have ha' : 0 < gain v S a := (H.nonneg a).trans_lt ha
  have hin : a ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha'⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image choices
    (fun i => p i / gain v S i) ⟨a,hin⟩
  have hj' : 0 < gain v S j := (Finset.mem_filter.mp hj).2
  have fresh : j ∉ S := by
    intro hj0
    simp [gain,Finset.insert_eq_of_mem hj0] at hj'
  let u := p j / gain v S j
  have tu : t ≤ u := (le_div_iff₀ hj').mpr (ok j)
  have u1 : u ≤ 1 := (hmin a hin).trans ((div_le_one ha').mpr ha.le)
  have safe : ∀ i, u*gain v S i ≤ p i := by
    intro i
    rcases (gain_bounds H S i).1.eq_or_lt with he|he
    · rw [← he, mul_zero]
      exact H.nonneg i
    exact (le_div_iff₀ he).mp (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
  refine ⟨j,fresh,hj',u,tu,u1,div_mul_cancel₀ _ hj'.ne',safe,fun i => ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (H.decrease _ _ (Finset.subset_insert j S) i) (ht.trans tu)).trans (safe i)

/-- Construct a nested schedule of length at most one plus the unused labels. -/
theorem greedy_suffix (H : Table v p B) (k : ℕ) (budget : Fintype.card ι ≤ S.card + k)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (ok : ∀ i, t*gain v S i ≤ p i) :
    ∃ D : Plan ι, D.length ≤ k+1 ∧ Suffix v p B S t D := by
  induction k generalizing S t with
  | zero =>
    have hu : S = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
    have done : ∀ i, gain v S i ≤ p i := by
      intro i
      simpa [gain,hu] using H.nonneg i
    exact ⟨_,le_rfl,stop_suffix H ht ht1 done⟩
  | succ k ih =>
    rcases choose_step H ht ok with done|⟨j,fresh,_,u,tu,u1,hit,safe,next⟩
    · exact ⟨[(S,1-t)], by simp,stop_suffix H ht ht1 done⟩
    have smaller : Fintype.card ι ≤ (insert j S).card + k := by
      rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨D,len,tail⟩ := ih smaller (ht.trans tu) u1 next
    exact ⟨(S,u-t)::D,Nat.succ_le_succ len,extend_suffix H ht tu safe fresh hit tail⟩

end DimensionTables
