module

public import CommonBounds.SmallGrid
public import CommonBounds.Intervals
public import CommonBounds.Prices

/-! # Exact stationarity, interpolation at a node and a failed probabilistic reading -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {F : Sheet} {n k : ℕ} {x y : ℝ}

theorem Copula.exact_stop (c : Copula F)
    (fix : ∀ ⦃x y⦄, UnitPt x → UnitPt y → cycleSequence F (n+1) x y = cycleSequence F n x y)
    (i : UnitPt x) (j : UnitPt y) : cycleSequence F n x y = alternatingLimit F x y := by
  have h := c.stages n
  have b : Separate 0 1 (cycleSequence F n) := by
    constructor
    · intro t u v
      have a : UnitPt t := ⟨u,v⟩
      apply (h.lift_bend a).transfer le_rfl le_rfl
      intro z p q
      obtain ⟨l,r⟩ := c.sandwich n (show UnitPt z from ⟨p,q⟩) a
      exact le_antisymm l (r.trans (fix ⟨p,q⟩ a).le)
    · intro t u v
      have a : UnitPt t := ⟨u,v⟩
      apply (h.lift.flip.lift_bend a).transfer le_rfl le_rfl
      exact fun _ p q => (fix a ⟨p,q⟩).symm
  exact le_antisymm (c.stage_hull n i j) (c.hull_under (c.monotone_stage (Nat.zero_le n)) b i j)

theorem blend_node (h : 0 < k) (i : Node k x) (f : ℝ → ℝ) : blend k f x = f x := by
  have c := cell_at h i.1
  have e := blend_eq h i.1 f
  apply mul_left_cancel₀ (sub_pos.mpr c.length).ne'
  rw [e]
  rcases c.outside h i with a|a
  · rw [le_antisymm c.lo a]
    ring
  · rw [le_antisymm a c.hi]
    ring

theorem estimate_node (h : 0 < k) (i : Node k x) (j : Node k y) (F : Sheet) (n : ℕ) :
    gridEstimate k n F x y = rounds k F n x y := by
  rw [gridEstimate,bilinear,blend_node h j,blend_node h i]

theorem row_origin (h : 0 < k) (F : Sheet) (y : ℝ) : rowSweep k F 0 y = F 0 y := by
  refine le_antisymm ?_ (row_above h (fun t => F t y) 0)
  apply csSup_le ⟨_,Set.mem_insert _ _⟩
  rintro t (rfl|⟨l,r,i,_,z,_⟩)
  · exact le_rfl
  exact False.elim (i.1.1.not_gt z)

theorem origin_kept (h : 0 < k) (F : Sheet) (n : ℕ) : gridEstimate k n F 0 0 = F 0 0 := by
  have j : Node k 0 := ⟨zero_pt,0,by simp⟩
  rw [estimate_node h j j]
  induction n with
  | zero => rfl
  | succ n v =>
    change rowSweep k (transposeSheet (rowSweep k (rounds k F n))) 0 0 = _
    rw [row_origin h,transposeSheet,row_origin h,v]

theorem noisy_example (k n : ℕ) (p : 0 < k) :
    let d := fun t : ℝ => t^2-1/8
    Readings k quadraticGap d (1/8) ∧ nodeTable k d 0 0 = -1/8 ∧
    gridEstimate k n (nodeTable k d) 0 0 = -1/8 ∧ ¬ Copula (gridEstimate k n (nodeTable k d)) := by
  intro d
  have j : Node k 0 := ⟨zero_pt,0,by simp⟩
  have s : deficitScan k d 0 0 = 1/8 := by
    have a := scan_ge p d j (le_refl 0) (le_refl 0)
    apply le_antisymm _ (by unfold d at a; linarith)
    unfold deficitScan
    refine csSup_le ⟨0-d 0,0,⟨j,le_rfl,le_rfl⟩,rfl⟩ ?_
    rintro _ ⟨z,⟨_,l,r⟩,rfl⟩
    rw [le_antisymm r l]
    norm_num [d]
  have e : nodeTable k d 0 0 = -1/8 := by
    rw [nodeTable,min_self,max_self,nodeEntry,s]
    norm_num
  have w := (origin_kept p (nodeTable k d) n).trans e
  refine ⟨⟨by norm_num,?_⟩,e,w,?_⟩
  · intro t _
    unfold inputDiagonal quadraticGap d
    constructor <;> linarith
  intro f
  linarith [f.zeroLeft zero_pt]

def changedQuarter (z t : ℝ) := if t = 1/4 then t^2+z else t^2

theorem changed_readings {z : ℝ} (e : |z| ≤ 1/64) :
    Readings 4 quadraticGap (changedQuarter z) (1/64) ∧ Shallow 4 (changedQuarter z) := by
  obtain ⟨l,r⟩ := abs_le.mp e
  constructor
  · refine ⟨by norm_num,?_⟩
    intro t _
    unfold changedQuarter inputDiagonal quadraticGap
    split <;> constructor <;> linarith
  refine ⟨by decide,?_,by norm_num [changedQuarter],by norm_num [changedQuarter]⟩
  intro t i
  unfold changedQuarter
  split
  · rename_i h
    rw [h]
    constructor <;> linarith
  exact square_shallow.gap i

theorem same_first_grid {z : ℝ} (e : |z| ≤ 1/64) (i : Node 4 x) (j : Node 4 y) :
    gridEstimate 4 1 (nodeTable 4 (changedQuarter z)) x y =
    gridEstimate 4 1 (nodeTable 4 squareCeiling) x y := by
  have h := (changed_readings e).2
  have g := square_shallow
  rw [estimate_node g.mesh i j,estimate_node g.mesh i j,h.first_cycle i j,g.first_cycle i j,
    h.changed i j,g.changed i j]
  by_cases u : y = 1/4
  · subst y
    have p : changedQuarter z (1/4) ≤ 1/4-1/(2*(4:ℕ):ℝ) := by
      rw [changedQuarter,ite_eq_left rfl]
      norm_num
      linarith [(abs_le.mp e).2]
    rw [max_eq_right p,max_eq_right (by norm_num [squareCeiling] :
      squareCeiling (1/4) ≤ 1/4-1/(2*(4:ℕ):ℝ))]
  simp only [changedQuarter,u,ite_false,squareCeiling]

theorem exact_center :
    gridEstimate 4 1 (nodeTable 4 squareCeiling) (1/2) (1/2) = 3/8 ∧
    quadraticBound (1/2) (1/2) - gridEstimate 4 1 (nodeTable 4 squareCeiling) (1/2) (1/2) =
      1/(96*Real.exp 1) := by
  have i : Node 4 (1/2) := ⟨by constructor <;> norm_num,2,by norm_num⟩
  have g := square_shallow
  rw [estimate_node g.mesh i i,g.first_cycle i i,g.same_sweep i,centre_value]
  norm_num [squareCeiling]

end CommonBounds
