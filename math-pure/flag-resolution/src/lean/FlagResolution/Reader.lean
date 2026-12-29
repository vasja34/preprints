module

public import FlagResolution

/-! # A family of rational exercises for the grid certificate

The three displayed ramp weights allow a reader to change a single grid reading.
All the other grid singles, except for its reflection, stay fixed.
-/

@[expose] public section
noncomputable section
namespace FlagResolution.Reader
open Filter Topology Grid MeasureTheory

def exercise (u x : ℝ) :=
  2*u * ramp 1 x + (1-8*u) * ramp 2 x + 6*u * ramp 3 x

variable {u : ℝ}

theorem start (u : ℝ) : exercise u 0 = 1/2 := by
  norm_num [exercise,ramp,line]
  ring

theorem first (u : ℝ) : exercise u 1 = 1/4 := by
  norm_num [exercise,ramp,line]
  ring

theorem second (u : ℝ) : exercise u 2 = u := by
  norm_num [exercise,ramp,line]
  ring

theorem last (u : ℝ) {x : ℝ} (h : 3 ≤ x) : exercise u x = 0 := by
  rw [exercise,ramp_zero (by norm_num : (0:ℝ) < 1) (by linarith : 1 ≤ x),
    ramp_zero (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ x),
    ramp_zero (by norm_num : (0:ℝ) < 3) h]
  ring

theorem admissible (l : 0 ≤ u) (h : u ≤ 1/8) : Profile (exercise u) 1 := by
  refine ⟨one_pos,?_,?_,?_,?_⟩
  · intro x
    rw [exercise,ramp_symm one_pos,ramp_symm (by norm_num : (0:ℝ) < 2),
      ramp_symm (by norm_num : (0:ℝ) < 3),exercise]
    ring
  · intro x y e
    apply add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (ramp_anti one_pos e) (by positivity : 0 ≤ 2*u))
      (mul_le_mul_of_nonneg_left (ramp_anti (by norm_num : (0:ℝ) < 2) e)
        (by linarith : 0 ≤ 1-8*u)))
    exact mul_le_mul_of_nonneg_left (ramp_anti (by norm_num : (0:ℝ) < 3) e) (by positivity)
  · intro j
    unfold drop
    simp only [radius_eq,mul_one]
    match j with
    | 0 => norm_num [start,first,second]; linarith
    | 1 => norm_num [first,second,last u le_rfl]; linarith
    | 2 => norm_num [second,last u le_rfl,last u (by norm_num : (3:ℝ) ≤ 4)]; linarith
    | j+3 =>
      have e : (3:ℝ) ≤ ((j+3:ℕ):ℝ) := by push_cast; linarith
      rw [last u e,last u (by push_cast; linarith : 3 ≤ (((j+3)+1:ℕ):ℝ)),
        last u (by push_cast; linarith : 3 ≤ (((j+3)+1+1:ℕ):ℝ))]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 3] with j hj
    rw [mul_one,last u (by exact_mod_cast hj : 3 ≤ (j:ℝ))]

theorem costs (u : ℝ) :
    weight (exercise u) 1 0 = 2*u ∧ weight (exercise u) 1 1 = 1-8*u ∧
    weight (exercise u) 1 2 = 6*u := by
  norm_num [weight,diff,drop,radius_eq,first,second,start,last u le_rfl,
    last u (by norm_num : (3:ℝ) ≤ 4)]
  ring

theorem optimum (l : 0 ≤ u) (h : u ≤ 1/8) :
    IsLeast {b | ∃ P : Law, P.matchesOn (flat (exercise u)) (grid 1) ∧ P.tail 6 = b} (6*u) ∧
    IsGreatest {b | ∃ P : Law, P.matchesOn (flat (exercise u)) (grid 1) ∧ P.invDim = b} (1/4) := by
  have p := admissible l h
  have y := p.exact_law ℚ
  refine ⟨⟨⟨_,y,?_⟩,?_⟩,⟨⟨_,y,?_⟩,?_⟩⟩
  · have e := p.tail ℚ 2
    norm_num [radius_eq,second,last u le_rfl] at e
    exact e
  · rintro _ ⟨P,e,rfl⟩
    have b := Chains.exact_test one_pos (start u) three_plan e
    norm_num [pairSteps,second,last u le_rfl] at b
    exact b
  · rw [p.inverse,start,first]; norm_num
  · rintro _ ⟨P,e,rfl⟩
    have b := p.maximum P e
    rw [start,first] at b
    change P.invDim ≤ 1/4
    linarith

theorem changed :
    weight (exercise (1/12)) 1 0 = 1/6 ∧ weight (exercise (1/12)) 1 1 = 1/3 ∧
    weight (exercise (1/12)) 1 2 = 1/2 ∧ weight (exercise (1/16)) 1 0 = 1/8 ∧
    weight (exercise (1/16)) 1 1 = 1/2 ∧ weight (exercise (1/16)) 1 2 = 3/8 := by
  simp only [(costs _).1,(costs _).2.1,(costs _).2.2]
  norm_num

theorem rejected (h : 1/8 < u) (P : Law) : ¬ P.matchesOn (flat (exercise u)) (grid 1) := by
  intro e
  let i := Query.T 1 (-2) (-2)
  have hi : i.onSet (grid 1) := by
    exact ⟨⟨1,by norm_num⟩,⟨-2,by norm_num⟩,⟨-2,by norm_num⟩⟩
  have nonneg : 0 ≤ P.mean i := integral_nonneg fun ω => ((P.run ω).bounded i).1
  rw [e i hi] at nonneg
  have z : exercise u (-2) = 1-u := by norm_num [exercise,ramp,line]; ring
  norm_num [i,flat,inside,first,z,last u le_rfl] at nonneg
  linarith


theorem shared (l : 0 ≤ u) (h : u ≤ 1/8) (K : Type) [Field K] :
    let P := (admissible l h).law K
    P.matchesOn (flat (exercise u)) (grid 1) ∧ P.tail 6 = 6*u ∧ P.invDim = 1/4 := by
  let p := admissible l h
  refine ⟨p.exact_law K,?_,?_⟩
  · have e := p.tail K 2
    norm_num [radius_eq,second,last u le_rfl] at e
    exact e
  · rw [p.inverse,start,first]; norm_num

theorem five_lower {P : Law} {δ : ℝ} (e : Close P.mean (flat (exercise u)) δ data) :
    6*(u-18*δ) ≤ P.tail 6 := by
  rw [← pulls] at e
  have a := Chains.robust one_pos (start u) three_plan e
  norm_num [pairSteps,second,last u le_rfl] at a
  exact a

theorem tray {d x y z e f : ℤ} (p : 0 < d) (a : 0 ≤ e) (b : 0 ≤ f)
    (h : 2*x ≤ y+e) (k : x+y ≤ z+f) (v : 2*z ≤ d) :
    6*(x-e-f) ≤ if 6 ≤ d then d else 0 := by
  split <;> omega

theorem tickets (l : 0 ≤ u) (h : u ≤ 1/8) :
    0 ≤ 2*u ∧ 0 ≤ 1-8*u ∧ 0 ≤ 6*u ∧
    2*u+(1-8*u)+6*u = 1 ∧ 6*u/6 = u ∧ (1-8*u)/4 + 6*u/3 = 1/4 ∧
    2*u/2 + (1-8*u)/4 + 6*u/6 = 1/4 := by
  exact ⟨by positivity,by linarith,by positivity,by ring,by ring,by ring,by ring⟩

theorem fifths :
    weight (exercise (1/10)) 1 0 = 1/5 ∧ weight (exercise (1/10)) 1 1 = 1/5 ∧
    weight (exercise (1/10)) 1 2 = 3/5 ∧
    flat (exercise (1/6)) (.T 1 (-2) (-2)) = -1/12 := by
  simp only [(costs _).1,(costs _).2.1,(costs _).2.2]
  norm_num [flat,inside,exercise,ramp,line]

end FlagResolution.Reader
