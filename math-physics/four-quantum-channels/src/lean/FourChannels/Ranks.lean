module

public import FourChannels.Transport
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PartitionPathNorm

@[expose] public section
noncomputable section

/-! Numerical measurements of joint questions. The partition parameter is
different from the common real threshold used to read the filtration. -/

namespace FourChannels.Marked
open ArithmeticProofFramework FiniteMassSubmoduleSystem AbsoluteShtuka
open MeasureTheory ProbabilityTheory Set

variable {r k : ℕ}

def entropy (E : Setoid (Words r k)) := partitionEntropy (block r k) (question E)

def reading (ℓ : Nat.Primes) (t : ℝ) (E : Setoid (Words r k)) : ℝ :=
  rank (M := (witness.res ℓ).M) (((witness.res ℓ).F (path E)).step t)

theorem norm_sq (E : Setoid (Words r k)) : (path E).norm ^ 2 = entropy E :=
  (valid E).norm_eq_valuation_bound.trans (PartitionPath.entropy_pairing_of_le (on_block E) le_rfl).2

theorem strict_entropy {E G : Setoid (Words r k)} (h : E < G) : entropy G < entropy E := by
  have he : question E ≤ question G := fun _ _ a => h.le a
  apply lt_of_not_ge
  intro bad
  exact h.ne (pull_injective _ _ (y_identity_disjoint_sdiff_le_top_eq (on_block E) he bad))

theorem entropy_top : entropy (⊤ : Setoid (Words r k)) = 0 := by
  have e : question (⊤ : Setoid (Words r k)) = ⊤ := by
    apply Setoid.ext
    exact fun _ _ => Iff.rfl
  rw [entropy,e,top_eq_zero_disjoint_sdiff_le_top_eq]

theorem strictly_positive {E : Setoid (Words r k)} (h : E ≠ ⊤) : 0 < (path E).norm := by
  have e := strict_entropy (lt_top_iff_ne_top.mpr h)
  rw [entropy_top,← norm_sq] at e
  nlinarith [PartitionPath.norm_nonneg_partition_path_norm (path E)]

theorem three_readings (ℓ : Nat.Primes) (t : ℝ) (E : Setoid (Words r k)) :
    reading ℓ t E = rank (M := witness.M) (step E t) ∧
    reading ℓ t E = (witness.pl ℓ).T.localRank (witness.realize ℓ (step E t)) ∧
    reading ℓ t E = rank (M := (witness.res ℓ).M) (witness.red ℓ (step E t)) := by
  have e : reading ℓ t E = rank (M := (witness.res ℓ).M) (witness.red ℓ (step E t)) := by
    rw [reading,step,witness.red_step_F ℓ _ _ ⟨_,valid E⟩]
  have h := e.trans (witness.rank_red ℓ _)
  exact ⟨h,h.trans (witness.isPure_and_localRank_eq_rank ℓ _).2.symm,e⟩

theorem reading_move (ℓ : Nat.Primes) (t : ℝ) (p : Equiv.Perm (Words r k))
    (E : Setoid (Words r k)) : reading ℓ t (moved p E) = reading ℓ t E :=
  ((three_readings ℓ t _).2.2.trans ((transport p).ranks E t ℓ).2.2).trans
    (three_readings ℓ t E).1.symm

abbrev normal := gaussianReal 0 1

theorem calibrated (ℓ : Nat.Primes) (t : ℝ) {E : Setoid (Words r k)} (h : E ≠ ⊤) :
    reading ℓ t E = 1 - cdf normal (t/(path E).norm) := by
  let _ : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  rw [(three_readings ℓ t E).1,step,
    witness.toGaussianGeometry.step_eq_norm ⟨_,valid E⟩,gaussianRealReal,cdf_eq_real,
    ← probReal_compl_eq_one_sub measurableSet_Iic,compl_Iic]
  apply measureReal_congr
  rw [show {z : ℝ | t ≤ (path E).norm * z} = Ici (t/(path E).norm) by
    ext z; exact (div_le_iff₀' (strictly_positive h)).symm]
  exact Ioi_ae_eq_Ici.symm

theorem strict_normal : StrictMono (cdf normal) := by
  intro a b hab
  have nz : normal (Ioc a b) ≠ 0 := by
    intro h
    have v := (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : NNReal) ≠ 0)) h
    rw [Real.volume_Ioc,ENNReal.ofReal_eq_zero] at v
    exact (sub_pos.mpr hab).not_ge v
  have h : 0 < normal.real (Ioc a b) := ENNReal.toReal_pos nz (measure_ne_top _ _)
  have dis : Disjoint (Iic a) (Ioc a b) :=
    Set.disjoint_left.mpr (fun _ e f => (not_lt.mpr e) f.1)
  rw [cdf_eq_real,cdf_eq_real,← Iic_union_Ioc_eq_Iic hab.le,measureReal_union dis measurableSet_Ioc]
  exact lt_add_of_pos_right _ h

theorem strict_reading (ℓ : Nat.Primes) {t : ℝ} (ht : 0 < t)
    {E G : Setoid (Words r k)} (e : E < G) (h : G ≠ ⊤) : reading ℓ t G < reading ℓ t E := by
  have v := strict_entropy e
  rw [← norm_sq,← norm_sq] at v
  have a := strictly_positive h
  have b := strictly_positive (ne_top_of_lt e)
  have f : (path G).norm < (path E).norm := by nlinarith
  rw [calibrated ℓ t h,calibrated ℓ t (ne_top_of_lt e)]
  exact sub_lt_sub_left (strict_normal (div_lt_div_of_pos_left ht a f)) _

theorem zero_reading (ℓ : Nat.Primes) {E : Setoid (Words r k)} (h : E ≠ ⊤) :
    reading ℓ 0 E = 1/2 := by
  let _ : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  have mirror : normal.map (fun x => -x) = normal := by rw [normal,gaussianReal_map_neg,neg_zero]
  have eq : normal.real (Iic 0) = normal.real (Ioi 0) := by
    conv_lhs => rw [← mirror,Measure.real,Measure.map_apply measurable_neg measurableSet_Iic]
    rw [show (fun x : ℝ => -x) ⁻¹' Iic (0:ℝ) = Ici 0 by ext; simp]
    exact measureReal_congr Ioi_ae_eq_Ici.symm
  have f := probReal_compl_eq_one_sub (μ := normal) (s := Iic (0:ℝ)) measurableSet_Iic
  rw [compl_Iic,← eq] at f
  rw [calibrated ℓ 0 h,zero_div,cdf_eq_real]
  linarith

end FourChannels.Marked
