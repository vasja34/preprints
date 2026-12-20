module

public import AbsoluteShtuka.Results.Statement
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PartitionPathNorm

@[expose] public section


/-!
Calibration and internal strict descent on the steps of a single
positive-norm path. No comparison theorem
between two independently constructed witnesses is required.
-/
noncomputable section
namespace AbsoluteShtuka
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem MeasureTheory ProbabilityTheory Set Filter Topology

/-- The singleton indicator is admissible. -/
theorem valid : path.IsFinitelySupportedFiltration := ⟨{coordinate},PartitionPath.zero_le_one_move le_rfl⟩

theorem positive : 0 < path.norm := by
  refine lt_of_le_of_ne (PartitionPath.norm_nonneg_partition_path_norm path) (Ne.symm ?_)
  rw [ne_eq,valid.norm_eq_zero_iff]
  intro eq
  have g := congrFun eq (1:ℝ)
  simp only [path,PartitionPath.zero,PartitionPath.F,one_pos.not_ge,↓reduceIte,le_refl] at g
  let x : SampleSpace MixedAlphabetIndex := fun _ => 0
  let y : SampleSpace MixedAlphabetIndex := fun i => ⟨1,CoordinateAlphabet.two_le i⟩
  have t : coordinatePartition ({coordinate} : Finset MixedAlphabetIndex) x y := by rw [g]; trivial
  have d := congrFun (show (fun n : ({coordinate} : Finset MixedAlphabetIndex) => x n) =
    fun n : ({coordinate} : Finset MixedAlphabetIndex) => y n from t) ⟨coordinate,by simp⟩
  exact Nat.zero_ne_one (congrArg Fin.val d)

abbrev law := gaussianReal 0 1
theorem continuous_cdf : Continuous (cdf law) := by
  let _ : NullSingletonClass law := nullSingletonClass_gaussianReal one_ne_zero
  apply continuous_iff_continuousAt.mpr
  intro x
  have m := (cdf law).mono
  have t := (cdf law).measure_singleton x
  rw [measure_cdf,measure_singleton,eq_comm,ENNReal.ofReal_eq_zero,sub_nonpos] at t
  rw [m.continuousAt_iff_leftLim_eq_rightLim,
    m.continuousWithinAt_Ioi_iff_rightLim_eq.mp ((cdf law).right_continuous x |>.mono Ioi_subset_Ici_self)]
  exact le_antisymm (m.leftLim_le le_rfl) t

/-- The tail uses one common scale, the norm of the fixed path. -/
theorem calibrate (A : ArithmeticGaussianGeometry) (b : ℝ) :
    rank (M := A.M) (step A b) = 1 - cdf law (b/path.norm) := by
  let _ : NullSingletonClass law := nullSingletonClass_gaussianReal one_ne_zero
  change rank (M := A.M) ((A.F path).step b) = _
  rw [A.toGaussianGeometry.step_eq_norm valid,gaussianRealReal,cdf_eq_real,← probReal_compl_eq_one_sub measurableSet_Iic,
    compl_Iic]
  apply measureReal_congr
  rw [show {z : ℝ | b ≤ path.norm * z} = Ici (b/path.norm) by
    ext z; exact (div_le_iff₀' positive).symm]
  exact Ioi_ae_eq_Ici.symm

variable (A : ArithmeticGaussianGeometry)

/-- Symmetry at zero and the absence of an atom give an exact half. -/
theorem half : rank (M := A.M) (step A 0) = (1:ℝ)/2 := by
  let _ : NullSingletonClass law := nullSingletonClass_gaussianReal one_ne_zero
  have mirror : law.map (fun x : ℝ => -x) = law := by rw [law,gaussianReal_map_neg,neg_zero]
  have e : law.real (Iic 0) = law.real (Ioi 0) := by
    conv_lhs => rw [← mirror,Measure.real,Measure.map_apply measurable_neg measurableSet_Iic]
    have h : (fun x : ℝ => -x) ⁻¹' (Iic (0:ℝ)) = Ici 0 := by ext; simp
    rw [h]
    exact measureReal_congr Ioi_ae_eq_Ici.symm
  have u := probReal_compl_eq_one_sub (μ := law) (s := Iic (0:ℝ)) measurableSet_Iic
  rw [compl_Iic,← e] at u
  rw [calibrate,zero_div,cdf_eq_real]
  linarith

theorem same_half (p : Nat.Primes) :
    let U := (A.F path).step 0
    rank (M := A.M) U = (1:ℝ)/2 ∧
    (A.pl p).T.localRank (A.realize p U) = (1:ℝ)/2 ∧
    rank (M := (A.res p).M) (A.red p U) = (1:ℝ)/2 := by
  let U := (A.F path).step 0
  exact ⟨half A,(A.isPure_and_localRank_eq_rank p U).2.trans (half A),(A.rank_red p U).trans (half A)⟩

theorem all_sizes (r : ℝ) (a : 0 < r) (b : r < 1) :
    ∃ t : ℝ, ∀ C : ArithmeticGaussianGeometry, rank (M := C.M) (step C t) = r := by
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atBot law).eventually
    (gt_mem_nhds (show 0 < 1-r by linarith))).exists
  obtain ⟨y,hy⟩ := ((tendsto_cdf_atTop law).eventually
    (lt_mem_nhds (show 1-r < 1 by linarith))).exists
  obtain ⟨z,hz⟩ := intermediate_value_univ x y continuous_cdf (show 1-r ∈ _ from ⟨hx.le,hy.le⟩)
  refine ⟨z*path.norm,fun C => ?_⟩
  rw [calibrate,mul_div_cancel_right₀ _ positive.ne',hz]
  ring

theorem uniform_mass : UniformMass := by
  intro r hr hr'
  obtain ⟨t, ht⟩ := all_sizes r hr hr'
  exact ⟨t, fun B p =>
    ⟨ht B, (B.isPure_and_localRank_eq_rank p (step B t)).2.trans (ht B), (B.rank_red p (step B t)).trans (ht B)⟩⟩

-- Every interval of positive measured lengths forces a strictly smaller subspace.
theorem infinite_step {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
    (F : ℝ → M.Sub Unit) (a : Antitone F)
    (sizes : ∀ r : ℝ, 0 < r → r < 1 → ∃ t, rank (M:=M) (F t) = r)
    (t : ℝ) (h : 0 < rank (M:=M) (F t)) :
    ¬ FiniteDimensional K (F t).1 := by
  classical
  intro fin
  let D (n : ℕ) := ∃ s, F s ≤ F t ∧ 0 < rank (M:=M) (F s) ∧ Module.finrank K (F s).1 = n
  have pos : ∃ n, D n := ⟨_,t,le_rfl,h,rfl⟩
  obtain ⟨s,small,hs,r⟩ := Nat.find_spec pos
  let l := min (rank (M:=M) (F s)) 1 / 2
  have hl : 0 < l := half_pos (lt_min hs zero_lt_one)
  have cut := half_lt_self (lt_min hs zero_lt_one)
  obtain ⟨u,hu⟩ := sizes l hl (cut.trans_le (min_le_right _ _))
  have less : rank (M:=M) (F u) < rank (M:=M) (F s) :=
    hu.trans_lt (cut.trans_le (min_le_left _ _))
  have step : F u < F s := by
    have non : ¬ F s ≤ F u := fun k => less.not_ge (strict_mono_rank.monotone k)
    exact lt_of_le_not_ge (a (le_of_not_ge fun k => non (a k))) non
  let _ : FiniteDimensional K (F s).1 := Submodule.finiteDimensional_of_le
    (show (F s).1 ≤ (F t).1 from small)
  have lt := Submodule.finrank_lt_finrank_of_lt (show (F u).1 < (F s).1 from step)
  have minrank : Nat.find pos ≤ Module.finrank K (F u).1 :=
    Nat.find_min' pos ⟨u,step.le.trans small,hu.symm ▸ hl,rfl⟩
  exact lt.not_ge (r.trans_le minrank)

theorem infinite_half (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    ¬ FiniteDimensional ℚ ((A.F path).step 0).1 ∧
    ¬ FiniteDimensional (AlgebraicClosureZMod p) (A.red p ((A.F path).step 0)).1 := by
  have h (r : ℝ) (hr : 0 < r) (ht : r < 1) := (all_sizes r hr ht).imp fun _ e => e A
  refine ⟨infinite_step (M:=A.M) (A.F path).step (A.F path).anti h 0 ?_,
    infinite_step (M:=(A.res p).M) (fun t => A.red p ((A.F path).step t))
      ((A.red p).monotone.comp_antitone (A.F path).anti) ?_ 0 ?_⟩
  · rw [(same_half A p).1]; norm_num
  · intro r hr ht
    obtain ⟨t,e⟩ := h r hr ht
    exact ⟨t,(A.rank_red p _).trans e⟩
  · rw [(same_half A p).2.2]; norm_num

/-- Both comparisons concern subspaces inside the cut at zero. -/
theorem half_step (B : ArithmeticGaussianGeometry) (p : Nat.Primes) : HalfStep B p :=
  ⟨same_half B p, infinite_half B p⟩

end AbsoluteShtuka
