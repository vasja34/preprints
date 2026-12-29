module

public import CommonBounds.Notch

/-! # Optimal leading coefficient in the inverse modulus -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

/-- Uniform deterministic error, without a copula assumption on observations. -/
def NearSheet (B H : Sheet) (ε : ℝ) : Prop :=
  Under B (addOffset H ε) ∧ Under H (addOffset B ε)

def inverseDifferences (ε : ℝ) : Set ℝ :=
  {d | ∃ q r z, Tent q ∧ Tent r ∧ UnitPt z ∧ NearSheet (commonBound q) (commonBound r) ε ∧
    d = inputDiagonal q z - inputDiagonal r z}

def inverseModulus (ε : ℝ) := sSup (inverseDifferences ε)

def upperRadius (ε : ℝ) := ε+√(ε^2+ε/2)
def lowerRadius (ε : ℝ) := (√(ε^2+2*ε)-ε)/2

variable {q r : ℝ → ℝ} {ε d z : ℝ}

theorem inverse_origin (j : 0 ≤ ε) : 0 ∈ inverseDifferences ε := by
  have h := shelf_tent zero_lt_one
  have g : Under (commonBound (shelfGap 1)) (addOffset (commonBound (shelfGap 1)) ε) :=
    fun _ _ _ _ => le_add_of_nonneg_right j
  exact ⟨_,_,_,h,h,zero_pt,⟨g,g⟩,by ring⟩

theorem radius_le (j : 0 ≤ ε) (p : d^2 ≤ (1/2+2*d)*ε) : d ≤ upperRadius ε := by
  have e : 0 ≤ ε^2+ε/2 := by positivity
  have f := Real.sq_sqrt e
  unfold upperRadius
  by_contra! b
  have g : 0 < (d-ε-√(ε^2+ε/2))*(d-ε+√(ε^2+ε/2)) :=
    mul_pos (by linarith) (by linarith [Real.sqrt_nonneg (ε^2+ε/2)])
  linarith only [f,p,g]

theorem inverse_upper (j : 0 ≤ ε) : upperRadius ε ∈ upperBounds (inverseDifferences ε) := by
  rintro _ ⟨q,r,z,h,f,k,c,rfl⟩
  rcases le_or_gt (inputDiagonal q z) (inputDiagonal r z) with a|a
  · exact (sub_nonpos.mpr a).trans (show 0 ≤ upperRadius ε by unfold upperRadius; positivity)
  refine radius_le j ((inverse_stability h f k c.1 a).trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith [f.cap k,f.edge k]) j

theorem lower_radius_facts (i : 0 < ε) (j : ε ≤ 1/32) :
    0 < lowerRadius ε ∧ lowerRadius ε ≤ 1/8 ∧
    (lowerRadius ε)^2 = (1/2-lowerRadius ε)*ε := by
  have n := Real.sqrt_nonneg (ε^2+2*ε)
  have s := Real.sq_sqrt (show 0 ≤ ε^2+2*ε by positivity)
  have p : 0 < lowerRadius ε := by
    unfold lowerRadius
    by_contra! f
    linarith [mul_nonneg (show 0 ≤ ε-√(ε^2+2*ε) by linarith)
      (show 0 ≤ ε+√(ε^2+2*ε) by positivity)]
  have b : (lowerRadius ε)^2 = (1/2-lowerRadius ε)*ε := by
    unfold lowerRadius
    linarith only [s]
  refine ⟨p,?_,b⟩
  by_contra! t
  linarith [mul_pos p i,mul_pos (show 0 < lowerRadius ε-1/8 by linarith)
    (show 0 < lowerRadius ε+1/8 by positivity)]

theorem inverse_lower (i : 0 < ε) (j : ε ≤ 1/32) :
    lowerRadius ε ∈ inverseDifferences ε := by
  obtain ⟨p,b,e⟩ := lower_radius_facts i j
  let d := lowerRadius ε
  let Q := 1/2-d
  have f : 0 < Q := by unfold Q d; linarith
  have t : Q ≤ 1/2 := by unfold Q d; linarith
  have g : 2*d ≤ Q := by unfold Q d; linarith
  have u : Q+2*d ≤ 1-Q := by unfold Q; linarith
  obtain ⟨l,r⟩ := cut_pair f p.le g u
  rw [show (lowerRadius ε)^2/Q = ε from (div_eq_iff f.ne').mpr
    (by change _ = ε*(1/2-lowerRadius ε); linarith only [e])] at r
  refine ⟨_,_,Q,cut_tent f g,shelf_tent f,⟨f.le,by linarith⟩,⟨r,?_⟩,(cut_at_peak t p.le).symm⟩
  exact fun _ _ x y => (l x y).trans (le_add_of_nonneg_right i.le)

theorem inverse_bounds (i : 0 < ε) (j : ε ≤ 1/32) :
    lowerRadius ε ≤ inverseModulus ε ∧ inverseModulus ε ≤ upperRadius ε :=
  ⟨le_csSup ⟨_,inverse_upper i.le⟩ (inverse_lower i j),
   csSup_le ⟨_,inverse_origin i.le⟩ (fun _ e => inverse_upper i.le e)⟩

theorem lower_radius_ratio (i : 0 < ε) : lowerRadius ε/√ε = (√(ε+2)-√ε)/2 := by
  unfold lowerRadius
  rw [show ε^2+2*ε = ε*(ε+2) by ring,Real.sqrt_mul i.le,
    div_eq_iff (Real.sqrt_pos.mpr i).ne']
  linarith only [Real.sq_sqrt i.le]

theorem upper_radius_ratio (i : 0 < ε) : upperRadius ε/√ε = √ε+√(ε+1/2) := by
  unfold upperRadius
  rw [show ε^2+ε/2 = ε*(ε+1/2) by ring,Real.sqrt_mul i.le,
    div_eq_iff (Real.sqrt_pos.mpr i).ne']
  linarith only [Real.sq_sqrt i.le]

theorem inverse_limit :
    Tendsto (fun ε => inverseModulus ε/√ε) (𝓝[>] 0) (𝓝 (√2/2)) := by
  have l : Tendsto (fun ε : ℝ => (√(ε+2)-√ε)/2) (𝓝[>] 0) (𝓝 (√2/2)) := by
    have f : Continuous (fun ε : ℝ => (√(ε+2)-√ε)/2) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) (f.tendsto 0)
  have r : Tendsto (fun ε : ℝ => √ε+√(ε+1/2)) (𝓝[>] 0) (𝓝 (√2/2)) := by
    have f : Continuous (fun ε : ℝ => √ε+√(ε+1/2)) := by fun_prop
    have g : √((1:ℝ)/2) = √2/2 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr
        (by linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
    simpa only [Real.sqrt_zero,zero_add,g] using
      tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) (f.tendsto 0)
  have t : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1/32 := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/32)).filter_mono
        (nhdsWithin_le_nhds (s:= Ioi (0:ℝ)))] with ε i j using ⟨i,j.le⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l r
  · filter_upwards [t] with ε p
    rw [← lower_radius_ratio p.1]
    exact div_le_div_of_nonneg_right (inverse_bounds p.1 p.2).1 (Real.sqrt_nonneg _)
  filter_upwards [t] with ε p
  rw [← upper_radius_ratio p.1]
  exact div_le_div_of_nonneg_right (inverse_bounds p.1 p.2).2 (Real.sqrt_nonneg _)

end CommonBounds
