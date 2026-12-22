module

public import UnaryHeights.Comparison.Scalar
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PartitionPathNorm

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem MeasureTheory ProbabilityTheory Set Filter Topology
open IntegralRealization

def bit : MixedAlphabetIndex := (0,0)
abbrev path := PartitionPath.F (coordinatePartition ({bit} : Finset MixedAlphabetIndex))
theorem valid : path.IsFinitelySupportedFiltration := ⟨{bit},PartitionPath.zero_le_one_move le_rfl⟩

theorem positive : 0 < path.norm := by
  refine lt_of_le_of_ne (PartitionPath.norm_nonneg_partition_path_norm path) (Ne.symm ?_)
  rw [ne_eq,valid.norm_eq_zero_iff]
  intro eq
  have g := congrFun eq (1:ℝ)
  simp only [path,PartitionPath.zero,PartitionPath.F,one_pos.not_ge,↓reduceIte,le_refl] at g
  let x : SampleSpace MixedAlphabetIndex := fun _ => 0
  let y : SampleSpace MixedAlphabetIndex := fun i => ⟨1,CoordinateAlphabet.two_le i⟩
  have t : coordinatePartition ({bit} : Finset MixedAlphabetIndex) x y := by rw [g]; trivial
  have d := congrFun (show (fun n : ({bit} : Finset MixedAlphabetIndex) => x n) =
    fun n : ({bit} : Finset MixedAlphabetIndex) => y n from t) ⟨bit,by simp⟩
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

def gauge (b : ℝ) : Form Unit := .gen (⟨path,valid⟩,b)

theorem calibrate (A : ArithmeticGaussianGeometry) (b : ℝ) :
    num A (gauge b) = 1 - cdf law (b/path.norm) := by
  let _ : NullSingletonClass law := nullSingletonClass_gaussianReal one_ne_zero
  change rank (M := A.M) ((A.F path).step b) = _
  rw [A.toGaussianGeometry.step_eq_norm valid,gaussianRealReal,cdf_eq_real,← probReal_compl_eq_one_sub measurableSet_Iic,
    compl_Iic]
  apply measureReal_congr
  rw [show {z : ℝ | b ≤ path.norm * z} = Ici (b/path.norm) by
    ext z; exact (div_le_iff₀' positive).symm]
  exact Ioi_ae_eq_Ici.symm

theorem between {x y : ℝ} (lo : 0 ≤ x) (gap : x < y) (hi : y ≤ 1) :
    ∃ r : ℚ, ∀ A : ArithmeticGaussianGeometry, x < num A (gauge r) ∧ num A (gauge r) < y := by
  let m := 1 - (x+y)/2
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot law).eventually
    (gt_mem_nhds (show 0 < m by unfold m; linarith))).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop law).eventually
    (lt_mem_nhds (show m < 1 by unfold m; linarith))).exists
  obtain ⟨t,ht⟩ := intermediate_value_univ a b continuous_cdf (show m ∈ _ from ⟨ha.le,hb.le⟩)
  let f (u : ℝ) := 1 - cdf law (u/path.norm)
  have cont : Continuous f := continuous_const.sub (continuous_cdf.comp (continuous_id.div_const _))
  have mem : f (t*path.norm) ∈ Ioo x y := by
    unfold f
    rw [mul_div_cancel_right₀ _ positive.ne',ht]
    unfold m
    constructor <;> linarith
  obtain ⟨r,hr⟩ := Rat.denseRange_cast.exists_mem_open (cont.isOpen_preimage _ isOpen_Ioo)
    ⟨t*path.norm,mem⟩
  exact ⟨r,fun A => by rw [calibrate]; exact hr⟩

def Above (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (q : Probe) (r : ℚ) : Prop :=
  num A (gauge r) < read A p q

def Transfers (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  ∀ q r, Above A p q r → Above B p q r

theorem bounded (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (q : Probe) : read A p q ∈ Icc (0:ℝ) 1 := by
  unfold read
  rw [← forced]
  unfold ztest test
  exact ⟨ENNReal.toReal_nonneg,(strict_mono_rank.monotone le_top).trans (A.res p).mass.le⟩

theorem transfer_iff {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} :
    Transfers A B p ↔ ∀ q, read A p q ≤ read B p q := by
  unfold Transfers Above
  constructor
  · intro h q
    by_contra! g
    obtain ⟨r,d⟩ := between (bounded B p q).1 g (bounded A p q).2
    exact (d B).1.not_ge (h q r (d A).2).le
  · intro h q r t
    rw [calibrate] at t ⊢
    exact t.trans_le (h q)

end RankComparison
