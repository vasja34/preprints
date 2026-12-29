module

public import FlagResolution.Chains

/-! # The signed cost of each addition on the flat table -/

@[expose] public section
noncomputable section
namespace FlagResolution.Chains

def step (h : ℝ) (N : ℕ) (j : ℕ × ℕ) :=
  stepTests (level h N (j.1+j.2)) (level h N j.1) (level h N j.2)

def tests (h : ℝ) (N : ℕ) (s : Steps) : Set Query :=
  insert (.C (level h N 1)) (baseTests ∪ ⋃ j ∈ s, step h N j)

variable {h δ : ℝ} {s : Steps} {N : ℕ} {P : Law} {q R : ℝ → ℝ}

theorem grid_level (h : ℝ) (N n : ℕ) : level h N n ∈ grid h :=
  ⟨(N:ℤ)-n, by simp [level]⟩

theorem grid_tests {i : Query} (hi : i ∈ tests h N s) : i.onSet (grid h) := by
  have z := grid_zero h
  have e := grid_level h N
  have l (n : ℕ) := grid_neg (e n)
  simp only [tests,baseTests,Set.mem_insert_iff,Set.mem_singleton_iff,
    Set.mem_union,Set.mem_iUnion] at hi
  rcases hi with rfl | (rfl | rfl | rfl | rfl | rfl) | ⟨j,_,hj⟩
  · exact e _
  · exact ⟨z,z⟩
  · exact z
  · exact z
  · exact ⟨z,z⟩
  · exact ⟨z,z⟩
  simp only [step,stepTests,Set.mem_insert_iff,Set.mem_singleton_iff] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨e _,l _,l _⟩
  · exact e _
  · exact l _
  · exact l _
  · exact ⟨e _,l _⟩
  · exact ⟨e _,l _⟩

theorem step_cost (hh : 0 < h) (p : Plan s N) {j : ℕ × ℕ} (hj : j ∈ s) :
    price (flat q) h N j = q (N*h) := by
  obtain ⟨l,r,b⟩ := p.valid j hj
  have e : level h N (j.1+j.2) < level h N j.1 := by
    apply mul_lt_mul_of_pos_right _ hh
    push_cast
    linarith [Nat.cast_pos (α := ℝ) |>.mpr r]
  have f : level h N (j.1+j.2) < level h N j.2 := by
    apply mul_lt_mul_of_pos_right _ hh
    push_cast
    linarith [Nat.cast_pos (α := ℝ) |>.mpr l]
  have g : 0 ≤ level h N (j.1+j.2) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast b)) hh.le
  unfold price
  rw [defect_flat e f (by linarith)]
  congr 1
  unfold level
  push_cast
  ring

theorem robust (hh : 0 < h) (half : q 0 = 1/2) (p : Plan s N)
    (fit : Close P.mean (flat q) δ (tests h N s)) :
    (2*N:ℝ)*(q (((N:ℝ)-1)*h) - s.card*q (N*h) - 6*(s.card+1)*δ) ≤ P.tail (2*N) := by
  apply le_trans _ (probability h P p)
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have l := (abs_le.mp (fit (.C (level h N 1)) (Set.mem_insert _ _))).1
  rw [flat,level,Nat.cast_one] at l
  have e := center_close (fit.subset (fun _ hi => Set.mem_insert_of_mem _
    (Or.inl hi)))
  rw [center_flat half] at e
  have b : bill P.mean h N s ≤ ∑ _j ∈ s, (q (N*h) + 6*δ) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [← step_cost (q := q) hh p hj]
    apply defect_close
    apply fit.subset
    exact fun i hi => Set.mem_insert_of_mem _ (Or.inr
      (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,hi⟩⟩))
  rw [Finset.sum_const,nsmul_eq_mul] at b
  unfold signal
  rw [level,Nat.cast_one]
  linarith

theorem exact_test (hh : 0 < h) (half : q 0 = 1/2) (p : Plan s N)
    (fit : P.matchesOn (flat q) (grid h)) :
    (2*N:ℝ)*(q (((N:ℝ)-1)*h) - s.card*q (N*h)) ≤ P.tail (2*N) := by
  have x : Close P.mean (flat q) 0 (tests h N s) := by
    intro i hi
    rw [fit i (grid_tests hi),sub_self,abs_zero]
  simpa using robust hh half p x

end FlagResolution.Chains
