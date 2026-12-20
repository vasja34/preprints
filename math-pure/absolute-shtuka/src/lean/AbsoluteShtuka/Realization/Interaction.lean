module

public import AbsoluteShtuka
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.Closed

@[expose] public section


/-!
The rational intersection in the reader. The first cut moves, the second
always has size one half. No compatibility of reduction with intersections
is used. The positivity argument specializes AbsoluteShtuka.positive to (0,1).
-/
noncomputable section
namespace AbsoluteShtuka.Interaction
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Laws

abbrev other : MixedAlphabetIndex := (0, 1)
abbrev second := PartitionPath.F (coordinatePartition ({other} : Support))
abbrev central (A : ArithmeticGaussianGeometry) := (A.F second).step 0

theorem other_valid : second.IsFinitelySupportedFiltration := ⟨{other},PartitionPath.zero_le_one_move le_rfl⟩

theorem other_positive : 0 < second.norm := by
  refine lt_of_le_of_ne (PartitionPath.norm_nonneg_partition_path_norm second) (Ne.symm ?_)
  rw [ne_eq,other_valid.norm_eq_zero_iff]
  intro eq
  have g := congrFun eq (1:ℝ)
  simp only [second,PartitionPath.zero,PartitionPath.F,one_pos.not_ge,↓reduceIte,le_refl] at g
  let x : SampleSpace MixedAlphabetIndex := fun _ => 0
  let y : SampleSpace MixedAlphabetIndex := fun i => ⟨1,CoordinateAlphabet.two_le i⟩
  have t : coordinatePartition ({other} : Support) x y := by rw [g]; trivial
  have d := congrFun (show (fun n : ({other} : Support) => x n) =
    fun n : ({other} : Support) => y n from t) ⟨other,by simp⟩
  exact Nat.zero_ne_one (congrArg Fin.val d)

variable (A : ArithmeticGaussianGeometry)

theorem other_half : rank (M := A.M) (central A) = 1 / 2 := by
  refine Eq.trans ?_ (half A)
  unfold central step
  rw [A.toGaussianGeometry.step_eq_norm other_valid, A.toGaussianGeometry.step_eq_norm valid, gaussianRealReal, gaussianRealReal]
  have pos (d : ℝ) (h : 0 < d) : {z : ℝ | 0 ≤ d*z} = Set.Ici 0 := by
    ext z
    exact mul_nonneg_iff_of_pos_left h
  rw [pos _ other_positive, pos _ positive]

theorem separate (b : ℝ) :
    rank (M := A.M) (step A b ⊓ central A) =
      rank (M := A.M) (step A b) / 2 := by
  let Q := (forget A).q
  let I : Support := {coordinate}
  let J : Support := {other}
  have h : Disjoint I J := Finset.disjoint_singleton.mpr (by decide)
  have one : step A b ∈ supportedCuts Q I :=
    ⟨path,b,(on_iff _ _).mpr (PartitionPath.zero_le_one_move le_rfl),rfl⟩
  have two : central A ∈ supportedCuts Q J :=
    ⟨second,0,(on_iff _ _).mpr (PartitionPath.zero_le_one_move le_rfl),rfl⟩
  have prod : Q.M.Indep (fun ι _ => {S | GeneratedBy (supportedCuts Q I) ι S})
      (fun ι _ => {S | GeneratedBy (supportedCuts Q J) ι S}) :=
    fun S hS V hV => (check_laws A).independent I J h S V hS hV
  have e := prod.rank_inf_pow (submodule_system_gt _) (submodule_system_gt _)
    (S := step A b) (.gen one) (U := central A) (.gen two)
  change rank (M := A.M) (step A b ⊓ (central A).pow Unit) =
    rank (M := A.M) (step A b) * rank (M := A.M) (central A) at e
  rw [Sub.n_identity] at e
  exact e.trans (by rw [other_half]; ring)

theorem same (b : ℝ) :
    rank (M := A.M) (step A b ⊓ step A 0) =
      min (rank (M := A.M) (step A b)) (1 / 2) := by
  rw [← half A]
  rcases le_total b 0 with h|h
  · have e : step A 0 ≤ step A b := (A.F path).anti h
    rw [inf_eq_right.mpr e, min_eq_right (strict_mono_rank.monotone e)]
  · have e : step A b ≤ step A 0 := (A.F path).anti h
    rw [inf_eq_left.mpr e, min_eq_left (strict_mono_rank.monotone e)]

theorem two_halves :
    rank (M := A.M) (step A 0 ⊓ step A 0) = 1 / 2 ∧
    rank (M := A.M) (step A 0 ⊓ central A) = 1 / 4 := by
  rw [same, separate, half]
  norm_num

end AbsoluteShtuka.Interaction
