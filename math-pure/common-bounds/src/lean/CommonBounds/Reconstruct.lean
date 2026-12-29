module

public import CommonBounds.Inversion

/-! # The deterministic recovery radius with and without a shape requirement -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

def Compatible (H : Sheet) (ε : ℝ) (q : ℝ → ℝ) :=
  Tent q ∧ NearSheet (commonBound q) H ε

def possibleValues (H : Sheet) (ε z : ℝ) :=
  {a : ℝ | ∃ q, Compatible H ε q ∧ q z = a}

def bottomValue (H : Sheet) (ε z : ℝ) := sInf (possibleValues H ε z)

def recoveryRadius (ε : ℝ) := inverseModulus (2*ε)/2

def bestFit (ε : ℝ) (H : Sheet) (z : ℝ) :=
  min (min z (1-z)) (bottomValue H ε z + recoveryRadius ε)

/-- The returned function estimates q. Subtracting it from the identity estimates δ. -/
def RecoversAt (ε ρ : ℝ) (R : Sheet → ℝ → ℝ) : Prop :=
  ∀ ⦃H q⦄, Compatible H ε q → ∀ ⦃z⦄, UnitPt z →
    |inputDiagonal (R H) z - inputDiagonal q z| ≤ ρ

variable {H : Sheet} {q r : ℝ → ℝ} {z ε ρ : ℝ} {R : Sheet → ℝ → ℝ}

theorem possible_bound (i : UnitPt z) : 0 ∈ lowerBounds (possibleValues H ε z) := by
  rintro _ ⟨_,c,rfl⟩
  exact c.1.pos i

theorem Compatible.under (c : Compatible H ε q) (i : UnitPt z) :
    bottomValue H ε z ≤ q z :=
  csInf_le ⟨_,possible_bound i⟩ ⟨_,c,rfl⟩

theorem Compatible.bottom (c : Compatible H ε q) : Tent (bottomValue H ε) where
  bend := by
    intro x y t i l u k
    have a : UnitPt x := ⟨i,(l.trans u).trans k⟩
    have b : UnitPt t := ⟨(i.trans l).trans u,k⟩
    unfold Chord
    rcases (l.trans u).eq_or_lt with e|e
    · rw [show y = x by linarith,e]
      simp
    rw [← div_le_iff₀' (sub_pos.mpr e)]
    refine le_csInf ⟨_,q,c,rfl⟩ ?_
    rintro _ ⟨r,d,rfl⟩
    rw [div_le_iff₀' (sub_pos.mpr e)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (d.under a) (sub_nonneg.mpr u))
      (mul_le_mul_of_nonneg_left (d.under b) (sub_nonneg.mpr l))).trans (d.1.bend i l u k)
  pos := fun _ i => le_csInf ⟨_,q,c,rfl⟩ (fun _ v => possible_bound i v)
  cap := fun _ i => (c.under i).trans (c.1.cap i)
  edge := fun _ i => (c.under i).trans (c.1.edge i)

theorem recovery_nonneg (j : 0 ≤ ε) : 0 ≤ recoveryRadius ε :=
  div_nonneg (le_csSup ⟨_,inverse_upper (by positivity)⟩ (inverse_origin (by positivity))) (by norm_num)

theorem Compatible.proper (c : Compatible H ε q) (j : 0 ≤ ε) : Tent (bestFit ε H) where
  bend := by
    intro x y t i l u k
    have a : Chord (fun v => v) x y t := by unfold Chord; linarith
    have b : Chord (fun v => 1-v) x y t := by unfold Chord; linarith
    exact (a.infimum b l u).infimum (c.bottom.bend.offset (recoveryRadius ε) i l u k) l u
  pos := fun _ i => le_min (le_min i.1 (sub_nonneg.mpr i.2))
    (add_nonneg (c.bottom.pos i) (recovery_nonneg j))
  cap := fun _ _ => (min_le_left _ _).trans (min_le_left _ _)
  edge := fun _ _ => (min_le_left _ _).trans (min_le_right _ _)

theorem Compatible.diameter (c : Compatible H ε q) (d : Compatible H ε r)
    (j : 0 ≤ ε) (i : UnitPt z) : q z-r z ≤ inverseModulus (2*ε) := by
  have h : q z-r z ∈ inverseDifferences (2*ε) := by
    refine ⟨_,_,_,d.1,c.1,i,⟨?_,?_⟩,by unfold inputDiagonal; ring⟩
    · intro x y a b
      have g := d.2.1 a b
      have l := c.2.2 a b
      unfold addOffset at *
      linarith
    intro x y a b
    have g := c.2.1 a b
    have l := d.2.2 a b
    unfold addOffset at *
    linarith
  exact le_csSup ⟨_,inverse_upper (by positivity)⟩ h

theorem best_fit_recovers (j : 0 ≤ ε) : RecoversAt ε (recoveryRadius ε) (bestFit ε) := by
  intro H q c z i
  have a : q z-2*recoveryRadius ε ≤ bottomValue H ε z := by
    refine le_csInf ⟨_,q,c,rfl⟩ ?_
    rintro _ ⟨r,b,rfl⟩
    unfold recoveryRadius
    linarith only [c.diameter b j i]
  have k : q z-recoveryRadius ε ≤ bestFit ε H z :=
    le_min (le_min (by linarith [c.1.cap i,recovery_nonneg j])
      (by linarith [c.1.edge i,recovery_nonneg j])) (by linarith)
  have l : bestFit ε H z ≤ bottomValue H ε z+recoveryRadius ε := min_le_right _ _
  unfold inputDiagonal
  exact abs_le.mpr ⟨by linarith [c.under i],by linarith⟩

theorem RecoversAt.lower_bound (g : RecoversAt ε ρ R) (j : 0 ≤ ε) : recoveryRadius ε ≤ ρ := by
  unfold recoveryRadius inverseModulus
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply csSup_le ⟨_,inverse_origin (by positivity)⟩
  rintro _ ⟨q,r,z,h,f,i,c,rfl⟩
  let B := fun x y => (commonBound q x y+commonBound r x y)/2
  have bounds : ∀ ⦃x y⦄, UnitPt x → UnitPt y →
      (commonBound q x y ≤ B x y+ε ∧ B x y ≤ commonBound q x y+ε) ∧
      (commonBound r x y ≤ B x y+ε ∧ B x y ≤ commonBound r x y+ε) := by
    intro x y a b
    have t := c.1 a b
    have u := c.2 a b
    unfold addOffset at t u
    unfold B
    constructor <;> constructor <;> linarith
  have t : Compatible B ε q :=
    ⟨h,fun _ _ a b => (bounds a b).1.1,fun _ _ a b => (bounds a b).1.2⟩
  have u : Compatible B ε r :=
    ⟨f,fun _ _ a b => (bounds a b).2.1,fun _ _ a b => (bounds a b).2.2⟩
  linarith only [(abs_le.mp (g t i)).1,(abs_le.mp (g u i)).2]

theorem minimax_recovery (j : 0 ≤ ε) :
    IsLeast {ρ | ∃ R, RecoversAt ε ρ R} (recoveryRadius ε) ∧
    IsLeast {ρ | ∃ R, RecoversAt ε ρ R ∧ ∀ ⦃H q⦄, Compatible H ε q → Tent (R H)}
      (recoveryRadius ε) := by
  constructor
  · exact ⟨⟨_,best_fit_recovers j⟩,by rintro _ ⟨_,r⟩; exact r.lower_bound j⟩
  exact ⟨⟨_,best_fit_recovers j,fun _ _ c => c.proper j⟩,by
    rintro _ ⟨_,r,_⟩
    exact r.lower_bound j⟩

theorem recovery_limit : Tendsto (fun ε => recoveryRadius ε/√ε) (𝓝[>] 0) (𝓝 (1/2)) := by
  have g : Tendsto (fun ε : ℝ => 2*ε) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [mul_comm] using zoom (by norm_num : (0:ℝ) < 2)
  have t := (inverse_limit.comp g).const_mul (√2/2)
  rw [show √(2:ℝ)/2*(√2/2) = 1/2 by
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with ε i
  have n : 0 < √ε := Real.sqrt_pos.mpr i
  change √2/2*(inverseModulus (2*ε)/√(2*ε)) = inverseModulus (2*ε)/2/√ε
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

end CommonBounds
