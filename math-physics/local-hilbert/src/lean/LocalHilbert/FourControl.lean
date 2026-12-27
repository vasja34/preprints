module

public import LocalHilbert.FourOptima

/-! A failed shortcut on the same inputs and a different plane in dimension four.
The shortcut passes every rank-one frequency. Two invertible frequencies disprove it. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Four

def trial : Weights := ![0,0,1,0,1,0,1,1,1,0,0,0,0,2,0]
def Y := mat 6 12 11 5

def demand (B : Mat 4) : ℕ :=
  let a := B (u 1) 0 + B (u 2) 1 + B (u 4) 2 + B (u 8) 3
  let b := B (u 2) 0 + B (u 4) 1 + B (u 8) 2 + B (u 3) 3
  14 * pulse a + 16 * (pulse b + pulse (a+b))

theorem demand_eq (B : Mat 4) :
    demand B = 14 * pulse (tr (B * 1)) + 16 * (pulse (tr (B * X)) + pulse (tr (B * (1+X)))) := by
  have hadd : tr (B*(1+X)) = tr (B*1) + tr (B*X) := by rw [mul_add,tr,tr,tr,map_add]
  rw [hadd,←mat_id,X,trace_cols,trace_cols]
  rfl

theorem complement : 1 + Y = Z := by
  have h : ∀ i, (1 + Y : Mat 4) (u i) = Z (u i) := by decide +kernel
  apply LinearMap.ext
  intro x
  obtain ⟨i,rfl⟩ := vec_all x
  exact h i

theorem field_pair : Y * Z = 1 ∧ Z * Y = 1 := by
  have h : ∀ i, Y (Z (u i)) = u i ∧ Z (Y (u i)) = u i := by decide +kernel
  constructor <;> apply LinearMap.ext <;> intro x <;> obtain ⟨i,rfl⟩ := vec_all x
  · exact (h i).1
  · exact (h i).2

theorem field_ranks : rank Y = 4 ∧ rank Z = 4 := by
  have hh (B C : Mat 4) (h : B * C = 1) : rank C = 4 := by
    have ht : LinearMap.ker C = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      have e : B (C x) = x := DFunLike.congr_fun h x
      rw [hx,map_zero] at e
      exact e.symm
    have hd := dimensions C
    rw [ht,finrank_bot,add_zero] at hd
    exact hd
  exact ⟨hh Z Y field_pair.2,hh Y Z field_pair.1⟩

set_option maxHeartbeats 4000000 in
theorem weak_checks : ∀ i j, demand (dyad (u i) (phi j)) ≤
    totalVotes trial (dyad (u i) (phi j)) := by decide +kernel

theorem all_dyads {B : Mat 4} (h : rank B = 1) : demand B ≤ totalVotes trial B := by
  obtain ⟨a,b,_,_,rfl⟩ := split_one h
  obtain ⟨i,rfl⟩ := vec_all a
  obtain ⟨j,rfl⟩ := form_all b
  exact weak_checks i j

theorem rejects :
    (∑ j, trial j) = 7 ∧ demand Y = 32 ∧ demand Z = 32 ∧
      totalVotes trial Y = 30 ∧ totalVotes trial Z = 30 := by decide +kernel

theorem gap : (105/46 : ℝ) < 265/116 := by norm_num

end LocalHilbert.Four
