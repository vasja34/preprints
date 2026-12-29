module

public import HiddenDimension.Mixture

@[expose] public section

namespace LastCut
open Finset Atoms FullTable

abbrev Cells (n : ℕ) := Fin n → Fin n → ℝ
variable {n : ℕ}

noncomputable def pad (m : Cells n) : Grid n :=
  Fin.cons (Fin.cons 0 fun j => 2 * ∑ i, m j i - ∑ i, m i j)
    (fun i => Fin.cons 0 (m i))

noncomputable def inner (x : Grid n) : Cells n := fun i j => x i.succ j.succ
noncomputable def plain (m : Counts n) : Cells n := fun i j => (m i j:ℝ)
noncomputable def data (n : ℕ) (t : Sheet) : Cells n := fun i j => mass t i j
noncomputable def tariff (n : ℕ) (t : Sheet) := dyad n * max (height (pad (data n t))) 0

theorem pad_left (m : Cells n) (i : Level n) : pad m i 0 = 0 := by
  cases i using Fin.cases <;> simp [pad]

theorem pad_slack (m : Cells n) (j : Fin n) :
    pad m 0 j.succ = 2 * ∑ i, m j i - ∑ i, m i j := by simp [pad]

theorem pad_inside (m : Cells n) (i j : Fin n) : pad m i.succ j.succ = m i j := by
  simp [pad]

theorem pad_row (m : Cells n) (i : Fin n) : row (pad m) i.succ = ∑ j, m i j := by
  rw [row,Fin.sum_univ_succ]
  simp [pad_left,pad_inside]

theorem padded {m : Cells n} (p : ∀ i j, 0 ≤ m i j)
    (low : ∀ i j, j < i → m i j = 0)
    (bound : ∀ j, ∑ i, m i j ≤ 2 * ∑ i, m j i) : Flow (pad m) := by
  refine ⟨⟨?_,?_,pad_left _⟩,?_⟩
  · intro i j
    cases j using Fin.cases
    · rw [pad_left]
    · rename_i j
      cases i using Fin.cases
      · rw [pad_slack]
        exact sub_nonneg.mpr (bound j)
      · rw [pad_inside]
        exact p _ _
  · intro i j h
    cases j using Fin.cases
    · exact pad_left _ _
    · cases i using Fin.cases
      · exact ((Fin.zero_le _).not_gt h).elim
      · rw [pad_inside]
        exact low _ _ (Fin.succ_lt_succ_iff.mp h)
  · intro j nz
    obtain ⟨a,rfl⟩ : ∃ a : Fin n, a.succ = j := ⟨j.pred nz,Fin.succ_pred j nz⟩
    rw [Fin.sum_univ_succ,pad_slack,pad_row]
    simp only [pad_inside,sub_add_cancel]

theorem Flow.volume_eq {x : Grid n} (f : Flow x) :
    volume x = 2 * ∑ i, ∑ j, inner x i j := by
  rw [volume,f.size_eq]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [row,Fin.sum_univ_succ,f.zero,zero_add]
  rfl

theorem padded_counts {m : Counts n} (h : Legal 2 m) :
    Flow (pad (plain m)) ∧ Integral (pad (plain m)) ∧
    volume (pad (plain m)) = ((2 * ∑ i, ∑ j, m i j : ℕ):ℝ) := by
  have b (j : Fin n) : ∑ i, plain m i j ≤ 2 * ∑ i, plain m j i := by
    unfold plain
    exact_mod_cast h.2 j
  have f := padded (m := plain m) (fun _ _ => Nat.cast_nonneg _)
    (fun i j l => by simp [plain,h.1 i j l]) b
  refine ⟨f,?_,?_⟩
  · intro i j
    cases j using Fin.cases
    · rw [pad_left]; exact count_zero
    · rename_i j
      cases i using Fin.cases
      · rw [pad_slack]
        have v : Count (∑ i, plain m j i) := count_sum fun i => ⟨m j i,rfl⟩
        have u : Count (∑ i, plain m i j) := count_sum fun i => ⟨m i j,rfl⟩
        have d : Count (2 * ∑ i, plain m j i) := by rw [two_mul]; exact v.add v
        exact d.sub u (b j)
      · rename_i i
        rw [pad_inside]
        exact ⟨m i j,rfl⟩
  · rw [f.volume_eq]
    simp [inner,pad_inside,plain]

theorem Tree.counts {x : Grid n} (t : Tree x) :
    ∃ m : Counts n, Legal 2 m ∧ (∀ i j, (m i j : ℝ) = inner x i j) ∧
    ((2 * ∑ i, ∑ j, m i j : ℕ):ℝ) = volume x := by
  choose m e using (fun i j : Fin n => t.whole i.succ j.succ)
  refine ⟨m,⟨?_,?_⟩,fun i j => (e i j).symm,?_⟩
  · intro i j h
    have p := t.low _ _ (Fin.succ_lt_succ_iff.mpr h)
    rw [e] at p
    exact_mod_cast p
  · intro j
    have v := t.bal j.succ (Fin.succ_ne_zero j)
    rw [Fin.sum_univ_succ,row,Fin.sum_univ_succ,t.zero,zero_add] at v
    simp_rw [e] at v
    have w : ∑ i, (m i j:ℝ) ≤ 2 * ∑ i, (m j i:ℝ) := by linarith [t.pos 0 j.succ]
    exact_mod_cast w
  · rw [t.volume_eq]
    simp [inner,e]

theorem from_sheet {t : Sheet} (f : Feasible n t) :
    Flow (pad (data n t)) ∧ volume (pad (data n t)) = 1 := by
  have low (i j : Fin n) (l : j < i) : data n t i j = 0 := by
    unfold data mass
    rw [f.1 i (j+1) (by omega) (by omega),f.1 (i+1) (j+1) (by omega) (by omega),
        f.1 i j (by omega) (by omega),f.1 (i+1) j (by omega) (by omega)]
    ring
  have g := padded (m := data n t) f.2.2.1 low f.2.2.2
  refine ⟨g,?_⟩
  rw [g.volume_eq]
  simp only [inner,pad_inside,data]
  have cols (i : Fin n) : ∑ j : Fin n, mass t i j = ∑ j ∈ range n, mass t i j :=
    Fin.sum_univ_eq_sum_range (mass t i) n
  simp_rw [cols]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, mass t i j)]
  have z (i : ℕ) (hi : i < n) : ∑ j ∈ range n, mass t i j = t i n - t (i+1) n := by
    unfold mass
    rw [sum_range_sub (fun j => t i j - t (i+1) j)]
    rw [f.1 i 0 (by omega) (by omega),f.1 (i+1) 0 (by omega) hi]
    ring
  rw [sum_congr rfl (fun i hi => z i (mem_range.mp hi)),sum_range_sub' (fun i => t i n),
      f.2.1,f.1 n n le_rfl le_rfl]
  ring

end LastCut
