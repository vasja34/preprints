module

public import SmithLayers.Free
public import SmithLayers.Pin

@[expose] public section
namespace SmithLayers
open Pascal
abbrev Triple := ℤ × ℤ × ℤ
def axisX : Triple := (1,0,0)
def axisY : Triple := (0,1,0)
def axisZ : Triple := (0,0,1)

def pairTail (n d : ℕ) : Triple :=
  axisY + (n+(n+1-d)).choose (n+1-d) • axisZ

/-- Integral array, prior to any quotient. -/
def emptyVector (n d : ℕ) :=
  (n+1).choose d • axisX + (2*(n+1)).choose d • pairTail n d

def otherVector (n j d : ℕ) :=
  (2*(n+1)-j).choose (d-j) • pairTail n d - (n+1-j).choose (d-j) • pairTail n j

def generators (n : ℕ) : Set Triple := {v |
  (∃ d, 0 < d ∧ d < n+1 ∧ v = emptyVector n d) ∨
  (∃ j d, 0 < j ∧ j < d ∧ d < n+1 ∧ v = otherVector n j d)}

def smithBasis (n : ℕ) : Set Triple :=
  {content (n+1) • axisX, content (n+1) • (axisY+axisZ), (content (n+1)*eps n) • axisZ}

variable {G : Type*} [AddCommGroup G] {n : ℕ}

theorem test_generators (n : ℕ) (q : Triple →+ G) :
    generators n ⊆ q.ker ↔
    reduced (n+1) (q axisX) (heavyTail n (q axisY) (-(q axisZ))) := by
  have h (d) : q (pairTail n d) = heavyTail n (q axisY) (-(q axisZ)) d := by
    simp only [pairTail,heavyTail,map_add,map_nsmul,smul_neg,sub_neg_eq_add]
  constructor
  · intro H
    constructor
    · intro d p c
      have v : q (emptyVector n d) = 0 := H (Or.inl ⟨d,p,c,rfl⟩)
      simpa only [emptyVector,map_add,map_nsmul,h] using v
    · intro j d p u c
      have v : q (otherVector n j d) = 0 := H (Or.inr ⟨j,d,p,u,c,rfl⟩)
      simpa only [otherVector,map_sub,map_nsmul,h,sub_eq_zero] using v
  · rintro ⟨a,b⟩ v (⟨d,p,c,rfl⟩|⟨j,d,p,u,c,rfl⟩)
    · change q (emptyVector n d) = 0
      simp only [emptyVector,map_add,map_nsmul,h]
      exact a d p c
    · change q (otherVector n j d) = 0
      simp only [otherVector,map_sub,map_nsmul,h,sub_eq_zero]
      exact b j d p u c

theorem same_tests (b : 3 ≤ n) (q : Triple →+ G) :
    generators n ⊆ q.ker ↔ smithBasis n ⊆ q.ker := by
  rw [test_generators,bridge,smith_layers b]
  simp [smithBasis,Set.insert_subset_iff,-nsmul_eq_mul]

/-- Equality in the ambient group, including the embedding. -/
theorem column_lattice (b : 3 ≤ n) :
    AddSubgroup.closure (generators n) = AddSubgroup.closure (smithBasis n) := by
  have comparison (H : AddSubgroup Triple) : generators n ⊆ H ↔ smithBasis n ⊆ H := by
    simpa only [QuotientAddGroup.ker_mk'] using same_tests b (QuotientAddGroup.mk' H)
  exact le_antisymm ((AddSubgroup.closure_le _).mpr ((comparison _).mpr AddSubgroup.subset_closure))
    ((AddSubgroup.closure_le _).mpr ((comparison _).mp AddSubgroup.subset_closure))

end SmithLayers
