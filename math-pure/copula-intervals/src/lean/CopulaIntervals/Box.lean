module

public import CopulaIntervals.Closed

@[expose] public section
namespace OrderSeven
open Prefix

def Retained (lower : ℤ) (t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1/2 ∧ (lower = 2 → t = 0)

theorem peak_coordinate (i j : ℕ) :
    face 0 0 i j = (peak i j : ℝ)/2 := by
  unfold peak face
  by_cases a : i = 2 ∧ j = 5
  · obtain ⟨rfl,rfl⟩ := a
    rw [show twice 2 5 = 4 by decide]
    norm_num
  by_cases b : i = 5 ∧ j = 2
  · simp [b]
    norm_num
  simp [half,a,b]

theorem encloses_iff (a b : Table) :
    Encloses a b ↔ Within 7 a b (face 0 0) := by
  constructor
  · intro h i j hi hj
    obtain ⟨u,v⟩ := h i j hi hj
    rw [peak_coordinate]
    have l : 2 * (a i j : ℝ) ≤ peak i j := by exact_mod_cast u
    have r : (peak i j : ℝ) ≤ 2 * b i j := by exact_mod_cast v
    constructor <;> linarith
  · intro h i j hi hj
    have s := h i j hi hj
    rw [peak_coordinate] at s
    have l : 2 * (a i j : ℝ) ≤ peak i j := by linarith
    have r : (peak i j : ℝ) ≤ 2 * b i j := by linarith
    exact_mod_cast And.intro l r

theorem retained_iff (a b : ℤ) (t : ℝ)
    (cover : (a : ℝ) ≤ 2 ∧ (2:ℝ) ≤ b) (l : 0 ≤ t) (r : t ≤ 1/2) :
    ((a : ℝ) ≤ 2-t ∧ 2-t ≤ (b : ℝ)) ↔ Retained a t := by
  constructor
  · intro h
    refine ⟨l,r,?_⟩
    intro eq
    rw [eq] at h
    push_cast at h
    linarith
  · intro q
    by_cases e : a = 2
    · rw [q.2.2 e, sub_zero]
      exact cover
    have u : a ≤ 2 := by exact_mod_cast cover.1
    have v : (a : ℝ) ≤ 1 := by exact_mod_cast (by omega : a ≤ 1)
    constructor <;> linarith

theorem restrict_face {a b : Table} (h : Encloses a b) (u v : ℝ)
    (ul : 0 ≤ u) (ur : u ≤ 1/2) (vl : 0 ≤ v) (vr : v ≤ 1/2) :
    Within 7 a b (face u v) ↔ Retained (a 2 5) u ∧ Retained (a 5 2) v := by
  have cover := (encloses_iff a b).mp h
  have p := cover 2 5 (by decide) (by decide)
  have q := cover 5 2 (by decide) (by decide)
  simp [face] at p q
  have one := retained_iff _ _ u p ul ur
  have two := retained_iff _ _ v q vl vr
  constructor
  · intro k
    exact ⟨one.mp (k 2 5 (by decide) (by decide)),two.mp (k 5 2 (by decide) (by decide))⟩
  · rintro ⟨s,t⟩ i j hi hj
    by_cases l : i = 2 ∧ j = 5
    · obtain ⟨rfl,rfl⟩ := l
      exact one.mpr s
    by_cases m : i = 5 ∧ j = 2
    · obtain ⟨rfl,rfl⟩ := m
      exact two.mpr t
    simpa [face,l,m] using cover i j hi hj

theorem box_classification {a b : Table} (h : Encloses a b) (bad : ¬ HasPermutation a b)
    (f : Grid ℝ) : (RealCopula 7 f ∧ Within 7 a b f) ↔
    ∃ u v : ℝ, Retained (a 2 5) u ∧ Retained (a 5 2) v ∧
      ∀ i j, i ≤ 7 → j ≤ 7 → f i j = face u v i j := by
  rw [remaining_parameters h bad]
  constructor
  · rintro ⟨⟨u,v,x,y,z,w,e⟩,t⟩
    have m : Within 7 a b (face u v) := by
      intro i j hi hj
      rw [← e i j hi hj]
      exact t i j hi hj
    have p := (restrict_face h u v x y z w).mp m
    exact ⟨u,v,p.1,p.2,e⟩
  · rintro ⟨u,v,p,q,e⟩
    refine ⟨⟨u,v,p.1,p.2.1,q.1,q.2.1,e⟩, ?_⟩
    intro i j hi hj
    rw [e i j hi hj]
    exact (restrict_face h u v p.1 p.2.1 q.1 q.2.1).mpr ⟨p,q⟩ i j hi hj

end OrderSeven
