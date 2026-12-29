module

public import CommonBounds.PriceChain
public import CommonBounds.QuarterRow

/-! # The sharp price of a pair of cuts without imposing concavity -/

@[expose] public section
noncomputable section
namespace CommonBounds.Price

def freeLaw (B : Sheet) : Prop := Copula B ∧ Covers (BelowDiag squareCeiling) B
def uplift (B : Sheet) (t : ℝ) : ℝ := B t t-t^2

variable {s a b z : ℝ} {B : Sheet}

theorem inputs : Family (BelowDiag squareCeiling) :=
  ⟨⟨independence,independent_input⟩,fun _ h => h.1⟩

theorem cover_floor (g : freeLaw B) (i : UnitPt s) : s^2 ≤ B s s := by
  rw [sq]
  exact g.2 independent_input i i

theorem at_cut (i : UnitPt s) :
    Fits (BelowDiag squareCeiling) (s,a) ↔ s^2 ≤ a ∧ a ≤ s := by
  constructor
  · intro f
    exact ⟨by rw [sq]; exact f.2.2 independent_input,f.2.1⟩
  exact fun h => ⟨i,h.2,fun _ p => (p.2 i).trans h.1⟩

theorem two_contacts (i : 0 ≤ s) (h : s ≤ 1/2) (a b : ℝ) :
    Crossed (BelowDiag squareCeiling) (s^2,a) (s,b) := by
  have j : s^2 ≤ 1/4 := by nlinarith
  have u : UnitPt (s^2) := ⟨sq_nonneg _,by linarith⟩
  obtain ⟨F,f,g⟩ := quadratic_tent.upper_hit u
  rw [quadratic_contact_early u.1 j,Real.sqrt_sq i] at g
  rw [parabolic_quad] at f
  refine ⟨show s^2 ≤ s by nlinarith,fun _ r => g.ge.trans (r f),fun _ r => g.ge.trans (r f.flip)⟩

theorem pair_region (i : 0 ≤ s) (h : s ≤ 1/2) :
    (∃ B, freeLaw B ∧ B (s^2) (s^2) = a ∧ B s s = b) ↔
    ((s^2)^2 ≤ a ∧ a ≤ s^2) ∧ (s^2 ≤ b ∧ b ≤ s) ∧ 2*s^2 ≤ a+b := by
  have v : UnitPt s := ⟨i,by linarith⟩
  have u : UnitPt (s^2) := ⟨sq_nonneg _,by nlinarith⟩
  have p := chain_iff (ms := [(s^2,a),(s,b)]) inputs
    (by simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]; exact ⟨u,v⟩)
    (List.isChain_pair.mpr (two_contacts i h a b))
  simp only [realizes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    at_cut u,at_cut v,List.isChain_pair,Apart] at p
  have e : 2*s^2-a ≤ b ↔ 2*s^2 ≤ a+b := by constructor <;> intro l <;> linarith
  simpa only [freeLaw,and_assoc,e] using p

theorem total_cost (i : 0 ≤ s) (h : s ≤ 1/2) (g : freeLaw B) :
    s^2-(s^2)^2 ≤ uplift B (s^2)+uplift B s := by
  have a := (pair_region i h).mp ⟨B,g,rfl,rfl⟩
  unfold uplift
  linarith only [a.2.2]

theorem every_split (i : 0 ≤ s) (h : s ≤ 1/2) (l : 0 ≤ z) (r : z ≤ s^2-(s^2)^2) :
    ∃ B, freeLaw B ∧ uplift B (s^2) = z ∧ uplift B s = s^2-(s^2)^2-z := by
  have j : 2*s^2 ≤ s := by nlinarith
  obtain ⟨B,g,p,q⟩ := (pair_region (a := (s^2)^2+z) (b := 2*s^2-(s^2)^2-z) i h).mpr
    (by refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> linarith only [l,r,j,sq_nonneg (s^2)])
  refine ⟨B,g,?_,?_⟩
  · unfold uplift; rw [p]; ring
  · unfold uplift; rw [q]; ring

theorem worst_cut (i : 0 ≤ s) (h : s ≤ 1/2) :
    IsLeast {r | ∃ B, freeLaw B ∧ max (uplift B (s^2)) (uplift B s) = r}
      ((s^2-(s^2)^2)/2) := by
  have nonneg : 0 ≤ s^2-(s^2)^2 := by nlinarith [show s^2 ≤ 1 by nlinarith]
  constructor
  · obtain ⟨B,g,p,q⟩ := every_split (z := (s^2-(s^2)^2)/2) i h (by linarith) (by linarith)
    exact ⟨B,g,by rw [p,q,show s^2-(s^2)^2-(s^2-(s^2)^2)/2 = (s^2-(s^2)^2)/2 by ring,max_self]⟩
  rintro _ ⟨B,g,rfl⟩
  linarith only [total_cost i h g,le_max_left (uplift B (s^2)) (uplift B s),
    le_max_right (uplift B (s^2)) (uplift B s)]

theorem pair_example :
    (∀ B, freeLaw B → 15/256 ≤ uplift B (1/16)+uplift B (1/4)) ∧
    (∃ B, freeLaw B ∧ B (1/16) (1/16) = 17/512 ∧ B (1/4) (1/4) = 47/512) ∧
    IsLeast {r | ∃ B, freeLaw B ∧ max (uplift B (1/16)) (uplift B (1/4)) = r}
      (15/512) := by
  have h := pair_region (s := 1/4) (a := 17/512) (b := 47/512) (by norm_num) (by norm_num)
  have c := worst_cut (s := 1/4) (by norm_num) (by norm_num)
  norm_num at h c
  refine ⟨fun B g => ?_,h,c⟩
  have l := total_cost (s := 1/4) (by norm_num) (by norm_num) g
  norm_num at l
  exact l

theorem best_sum (i : 0 ≤ s) (h : s ≤ 1/2) :
    IsLeast {r | ∃ B, freeLaw B ∧ uplift B (s^2)+uplift B s = r} (s^2-(s^2)^2) := by
  constructor
  · have v : s^2 ≤ 1 := by nlinarith
    obtain ⟨B,g,p,q⟩ := every_split i h (le_refl 0) (by nlinarith [sq_nonneg s])
    exact ⟨B,g,by rw [p,q]; ring⟩
  rintro _ ⟨B,g,rfl⟩
  exact total_cost i h g

theorem scaled_pair (u v : ℝ) :
    (∃ B, freeLaw B ∧ B (1/16) (1/16) = u/256 ∧ B (1/4) (1/4) = v/256) ↔
    ((1 ≤ u ∧ u ≤ 16) ∧ (16 ≤ v ∧ v ≤ 64) ∧ 32 ≤ u+v) := by
  have q := pair_region (s := 1/4) (a := u/256) (b := v/256) (by norm_num) (by norm_num)
  rw [show (1/16:ℝ)=(1/4)^2 by norm_num,q]
  constructor <;> rintro ⟨⟨a,b⟩,⟨c,d⟩,e⟩ <;>
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> linarith

end CommonBounds.Price
