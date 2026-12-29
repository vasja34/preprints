module

public import CommonBounds.Certificate
public import CommonBounds.Global

/-! # The stationary grid in the worked example -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {k : ℕ} {x y z : ℝ} {d : ℝ → ℝ}

structure Shallow (k : ℕ) (d : ℝ → ℝ) : Prop where
  mesh : 0 < k
  gap : ∀ ⦃x⦄, Node k x → 0 ≤ x-d x ∧ x-d x ≤ 1/k
  zero : d 0 = 0
  top : d 1 = 1

theorem Shallow.off (h : Shallow k d) (i : Node k x) (j : Node k y) (a : x ≠ y) :
    nodeTable k d x y = min x y := by
  have w {x y : ℝ} (p : Node k x) (q : Node k y) (l : x < y) :
      nodeEntry k d x y = x := by
    have b : deficitScan k d x y ≤ y-x := by
      refine csSup_le ⟨x-d x,x,⟨p,le_rfl,l.le⟩,rfl⟩ ?_
      rintro _ ⟨t,⟨u,_,_⟩,rfl⟩
      exact (h.gap u).2.trans ((div_le_iff₀ (by exact_mod_cast h.mesh : (0:ℝ)<k)).mpr
        (Node.gap h.mesh p q l))
    exact min_eq_left (by linarith)
  unfold nodeTable
  rcases lt_or_gt_of_ne a with e|e
  · rw [min_eq_left e.le,max_eq_right e.le,w i j e]
  rw [min_eq_right e.le,max_eq_left e.le,w j i e]

theorem Shallow.same (h : Shallow k d) (i : Node k x) :
    nodeTable k d x x = d x := by
  have t : deficitScan k d x x ≤ x-d x := by
    refine csSup_le ⟨x-d x,x,⟨i,le_rfl,le_rfl⟩,rfl⟩ ?_
    rintro _ ⟨y,⟨_,l,e⟩,rfl⟩
    rw [le_antisymm e l]
  rw [nodeTable,min_self,max_self,nodeEntry,le_antisymm t (scan_ge h.mesh d i le_rfl le_rfl),
    sub_sub_cancel,min_eq_right (sub_nonneg.mp (h.gap i).1)]

theorem Shallow.same_sweep (h : Shallow k d) (j : Node k y) :
    rowSweep k (nodeTable k d) y y = max (d y) (y-1/(2*k)) := by
  have kp := h.mesh
  have u : 0 < (k:ℝ) := by positivity
  have p : 0 < 1/(k:ℝ) := by positivity
  have w := row_above h.mesh (fun t => nodeTable k d t y) y
  rw [h.same j] at w
  apply le_antisymm
  · refine csSup_le ⟨_,Set.mem_insert _ _⟩ ?_
    rintro b (e|⟨l,r,i,t,a,c,e⟩)
    · exact e.trans_le ((h.same j).le.trans (le_max_left _ _))
    dsimp only at e
    rw [e,h.off i j a.ne,h.off t j c.ne',min_eq_left a.le,min_eq_right c.le]
    apply le_max_of_le_right
    apply (div_le_iff₀ (sub_pos.mpr (a.trans c))).mpr
    have d1 := (div_le_iff₀ u).mpr (Node.gap kp i j a)
    have d2 := (div_le_iff₀ u).mpr (Node.gap kp j t c)
    rw [show 1/(2*(k:ℝ))=(1/k)/2 by ring]
    linarith only [mul_le_mul_of_nonneg_left d1 (sub_nonneg.mpr c.le),
      mul_le_mul_of_nonneg_left d2 (sub_nonneg.mpr a.le)]
  refine max_le w ?_
  rcases j.1.1.eq_or_lt with e|e
  · rw [← e,h.zero] at w
    rw [← e]
    exact (sub_le_self _ (by positivity)).trans w
  rcases j.1.2.eq_or_lt with b|b
  · rw [b,h.top] at w
    rw [b]
    exact (sub_le_self _ (by positivity)).trans w
  have a := (div_le_iff₀ u).mpr (Node.gap kp
    (show Node k 0 from ⟨zero_pt,0,by simp⟩) j e)
  have c := (div_le_iff₀ u).mpr (Node.gap kp j
    (show Node k 1 from ⟨one_pt,k,by simp⟩) b)
  obtain ⟨z,hz⟩ := j.2
  have m : Node k (y-1/k) := by
    refine ⟨⟨by linarith,by linarith⟩,z-1,?_⟩
    have r : (1:ℝ) ≤ z := by rw [← hz];exact (div_le_iff₀ u).mp (by linarith)
    rw [sub_mul,div_mul_cancel₀ _ u.ne',hz,Nat.cast_sub (by exact_mod_cast r),Nat.cast_one]
  have n : Node k (y+1/k) :=
    ⟨⟨by linarith,by linarith⟩,z+1,by rw [add_mul,div_mul_cancel₀ _ u.ne',hz,Nat.cast_add_one]⟩
  have l : y-1/(k:ℝ) < y := by linarith
  have r : y < y+1/(k:ℝ) := by linarith
  have v := row_concave kp (fun t => nodeTable k d t y) m j n l r
  have x := row_above kp (fun t => nodeTable k d t y) (y-1/k)
  have t := row_above kp (fun t => nodeTable k d t y) (y+1/k)
  rw [h.off m j l.ne,min_eq_left l.le] at x
  rw [h.off n j r.ne',min_eq_right r.le] at t
  unfold Chord at v
  unfold rowSweep
  rw [show 1/(2*(k:ℝ))=(1/k)/2 by ring]
  apply le_of_mul_le_mul_left _ p
  linarith only [v,mul_le_mul_of_nonneg_left x p.le,mul_le_mul_of_nonneg_left t p.le]

theorem Shallow.changed (h : Shallow k d) (i : Node k x) (j : Node k y) :
    rowSweep k (nodeTable k d) x y =
      if x = y then max (d y) (y-1/(2*k)) else min x y := by
  by_cases l : x = y
  · subst x
    rw [ite_eq_left rfl,h.same_sweep j]
  rw [ite_eq_right l]
  refine le_antisymm ?_ ((h.off i j l).ge.trans (sweep_top h.mesh _ i j))
  apply row_under _ i (g:=fun t => min t y)
  · intro t _
    exact min_le_left _ _
  intro a b c _ _ _ u v
  exact Chord.infimum (f:=fun t => t) (g:=fun _ => y)
    (by unfold Chord; linarith) (by unfold Chord; linarith) u.le v.le

theorem Shallow.first_cycle (h : Shallow k d) (i : Node k x) (j : Node k y) :
    rounds k (nodeTable k d) 1 x y = rowSweep k (nodeTable k d) x y := by
  have e : ∀ ⦃x y⦄, Node k x → Node k y →
      rowSweep k (nodeTable k d) x y = rowSweep k (nodeTable k d) y x := by
    intro t z u v
    rw [h.changed u v,h.changed v u]
    by_cases l : t=z
    · rw [l]
    rw [ite_eq_right l,ite_eq_right (Ne.symm l),min_comm]
  let A := rowSweep k (nodeTable k d)
  have w : GridUnder k (transposeSheet A) A := fun _ _ a b => (e b a).le
  have z := sweep_under w (sweep_rows h.mesh (nodeTable k d))
  exact le_antisymm ((z j i).trans (e j i).le) (sweep_top h.mesh (transposeSheet A) j i)

theorem Shallow.stationary (h : Shallow k d) (i : Node k x) (j : Node k y) :
    rowSweep k (rounds k (nodeTable k d) 1) x y = rounds k (nodeTable k d) 1 x y := by
  have e : GridUnder k (rounds k (nodeTable k d) 1) (rowSweep k (nodeTable k d)) :=
    fun _ _ a b => (h.first_cycle a b).le
  exact le_antisymm ((sweep_under e (sweep_rows h.mesh _) i j).trans (h.first_cycle i j).ge)
    (sweep_top h.mesh _ i j)

theorem square_shallow : Shallow 4 squareCeiling where
  mesh := by decide
  gap := by
    intro x h
    norm_num [squareCeiling]
    constructor
    · nlinarith [h.1.1,h.1.2]
    nlinarith [sq_nonneg (x-1/2)]
  zero := by norm_num [squareCeiling]
  top := by norm_num [squareCeiling]

theorem grid_values :
    nodeTable 4 squareCeiling (1/4) (1/4) = 1/16 ∧
    nodeTable 4 squareCeiling (1/2) (1/2) = 4/16 ∧
    nodeTable 4 squareCeiling (3/4) (3/4) = 9/16 ∧
    rowSweep 4 (nodeTable 4 squareCeiling) (1/4) (1/4) = 2/16 ∧
    rowSweep 4 (nodeTable 4 squareCeiling) (1/2) (1/2) = 6/16 ∧
    rowSweep 4 (nodeTable 4 squareCeiling) (3/4) (3/4) = 10/16 ∧
    rounds 4 (nodeTable 4 squareCeiling) 1 (1/2) (1/2) < quadraticBound (1/2) (1/2) := by
  have i : Node 4 (1/4) := ⟨by constructor <;> norm_num,1,by norm_num⟩
  have j : Node 4 (1/2) := ⟨by constructor <;> norm_num,2,by norm_num⟩
  have m : Node 4 (3/4) := ⟨by constructor <;> norm_num,3,by norm_num⟩
  have h := square_shallow
  rw [h.first_cycle j j,h.same i,h.same j,h.same m,h.same_sweep i,h.same_sweep j,h.same_sweep m,
    centre_value]
  norm_num [squareCeiling]
  positivity

end CommonBounds
