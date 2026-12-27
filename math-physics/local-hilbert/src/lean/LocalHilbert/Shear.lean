module

public import LocalHilbert.Coordinates
public import LocalHilbert.Recognition

/-! A realizable failure of the residual test without cancellation.
Change x to x+y, keeping every coordinate except x fixed. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Shear
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open SymplecticTomography SymplecticTomography.MarkedPaths
open scoped NNReal ENNReal Classical
variable (A : ArithmeticGaussianGeometry)

def site (i : ℕ) : MixedAlphabetIndex := (0,i)
def one (i : ℕ) : Block := {site i}
def atBit (i : ℕ) (x : Outcome) : Bit := x (site i)
def toggle (i j : ℕ) (x : Outcome) : Outcome :=
  Function.update x (site i) (atBit i x + atBit j x)

variable {i j : ℕ}

theorem here (x : Outcome) : atBit i (toggle i j x) = atBit i x + atBit j x :=
  Function.update_self _ _ _

theorem away {a : MixedAlphabetIndex} (h : a ≠ site i) (x : Outcome) :
    toggle i j x a = x a := Function.update_of_ne h _ _

theorem apart (h : i ≠ j) : site i ≠ site j := fun e => h (congrArg Prod.snd e)

theorem twice (h : i ≠ j) : Function.Involutive (toggle i j) := by
  intro x
  funext a
  by_cases e : a = site i
  · subst a
    have hj : atBit j (toggle i j x) = atBit j x := away (apart h.symm) x
    change atBit i (toggle i j (toggle i j x)) = atBit i x
    rw [here,here,hj,add_assoc,char_two,add_zero]
  rw [away e,away e]

def shift (h : i ≠ j) : renamingGroup MixedAlphabetIndex := by
  refine ⟨(twice h).toPerm, {site i,site j},?_,?_⟩
  · intro x
    apply funext
    intro a
    exact away (fun he => a.property (by simp [he])) x
  · intro x y he
    rw [coor_iff] at he ⊢
    intro a ha
    by_cases e : a = site i
    · subst a
      change atBit i (toggle i j x) = atBit i (toggle i j y)
      rw [here,here,show atBit i x = atBit i y from he _ ha,
        show atBit j x = atBit j y from he _ (by simp)]
    exact (away e x).trans ((he a ha).trans (away e y).symm)

@[instance_reducible] def parity (i j : ℕ) : Event :=
  Setoid.ker fun x => atBit i x + atBit j x

theorem single (x y : Outcome) :
    coordinatePartition (one i) x y ↔ atBit i x = atBit i y := by
  rw [coor_iff]
  simp [one,atBit]
  rfl

theorem action (h : i ≠ j) : SamplePartition.move (shift h).val
    (coordinatePartition (one i)) = parity i j := by
  refine Setoid.ext fun x y => ?_
  change coordinatePartition (one i) (toggle i j x) (toggle i j y) ↔
    atBit i x + atBit j x = atBit i y + atBit j y
  rw [single,here,here]

theorem other (h : i ≠ j) : SamplePartition.move (shift h).val
    (coordinatePartition (one j)) = coordinatePartition (one j) := by
  refine Setoid.ext fun x y => ?_
  change coordinatePartition (one j) (toggle i j x) (toggle i j y) ↔ _
  rw [single,single]
  rw [show atBit j (toggle i j x) = atBit j x from away (apart h.symm) x,
    show atBit j (toggle i j y) = atBit j y from away (apart h.symm) y]
theorem away_partition (h : i ≠ j) :
    SamplePartition.move (shift h).val (outsidePartition (one i)) =
      outsidePartition (one i) := by
  have ht (x : Outcome) : (fun n : {n // n ∉ one i} => toggle i j x n) =
      fun n : {n // n ∉ one i} => x n := by
    funext n
    exact away (fun e => n.property (Finset.mem_singleton.mpr e)) x
  refine Setoid.ext fun x y => ?_
  change ((fun n : {n // n ∉ one i} => toggle i j x n) =
      fun n : {n // n ∉ one i} => toggle i j y n) ↔ _
  rw [ht,ht]
  rfl

theorem fixed (h : i ≠ j) :
    PartitionPath.move (shift h).val (backward (one i)) = backward (one i) := by
  funext t
  simp only [backward,PartitionPath.move,PartitionPath.negativeStep,top_inf_eq]
  split_ifs
  · refine Setoid.ext fun x y => ?_
    exact (shift h).val.symm.injective.eq_iff
  · exact away_partition h
  · rfl

theorem apply_here (h : i ≠ j) : A.actFiltration (shift h) (A.F (forward (one i))) =
    indicator A (parity i j) := by
  rw [A.move_identity _ ⟨_,forward_on _⟩,forward,PartitionPath.move_identity_partition_path,
    action]
  rfl

theorem apply_elsewhere (h : i ≠ j) : A.actFiltration (shift h) (A.F (forward (one j))) =
    A.F (forward (one j)) := by
  rw [A.move_identity _ ⟨_,forward_on _⟩,forward,PartitionPath.move_identity_partition_path,other]

def point (i j : ℕ) := MarkedPaths.factor (one i) • indicator A (parity i j)

theorem genuine (i j : ℕ) : Marked A.toGaussianGeometry (point A i j) := by
  have hp : (parity i j).IsSupportedOn {site i,site j} := by
    intro x y he
    rw [coor_iff] at he
    exact congrArg₂ (·+·) (show atBit i x = atBit i y from he _ (by simp))
      (show atBit j x = atBit j y from he _ (by simp))
  obtain ⟨p,hp,he⟩ := stretch A.toGaussianGeometry
    ⟨_, PartitionPath.zero_le_one_move hp, (rfl : A.F _ = indicator A (parity i j))⟩
    (MarkedPaths.factor (one i))
  exact ⟨p,⟨_,hp⟩,he⟩

theorem right_angle (h : i ≠ j) :
    conePairing (point A i j) (up A.toGaussianGeometry (one i)) = 0 := by
  have hm := A.matrix_identity_renaming_group (shift h.symm)
    (A.F (forward (one j))) (A.F (forward (one i)))
  have hh : parity j i = parity i j := by
    unfold parity
    simp_rw [add_comm (atBit j _)]
  have hd : Disjoint (one j) (one i) := Finset.disjoint_singleton.mpr (apart h.symm)
  rw [apply_here,apply_elsewhere,hh,A.matrix_eq_zero_gaussian_geometry
    (forward_on _) (forward_on _) hd] at hm
  rw [point,up,matrix_identity_zero_smul_metric_space_theory,hm,mul_zero]
theorem norm_one (h : i ≠ j) : radius (point A i j) = 1 := by
  have hm := A.matrix_identity_renaming_group (shift h)
    (A.F (forward (one i))) (A.F (forward (one i)))
  rw [apply_here] at hm
  have hh : (one i).Nonempty := Finset.singleton_nonempty _
  apply (pow_left_inj₀ (show 0 ≤ radius (point A i j) from dist_nonneg)
    zero_le_one two_ne_zero).mp
  rw [← matrix_eq_pow,point,matrix_identity_zero_smul_metric_space_theory,hm,
    ← matrix_identity_zero_smul_metric_space_theory]
  change conePairing (up A.toGaussianGeometry (one i))
    (up A.toGaussianGeometry (one i)) = _
  rw [matrix_eq_pow,unit _ hh]

theorem opposite_reading (h : i ≠ j) :
    conePairing (point A i j) (down A.toGaussianGeometry (one i)) = -1 := by
  have hm := A.matrix_identity_renaming_group (shift h)
    (A.F (forward (one i))) (A.F (backward (one i)))
  rw [apply_here,A.move_identity _ ⟨_,backward_on _⟩,fixed] at hm
  rw [point,down,matrix_identity_zero_smul_metric_space_theory,hm,
    ←matrix_identity_zero_smul_metric_space_theory]
  change conePairing (up A.toGaussianGeometry (one i)) (down A.toGaussianGeometry (one i)) = _
  rw [(matrix_identity_prod_mk_left_hn (opposite _ _)).2.1,
    unit _ (show (one i).Nonempty from Finset.singleton_nonempty _),one_pow]

def reversed (i : ℕ) : SignedAxes Unit A.M.F where
  pos _ := down A.toGaussianGeometry (one i)
  neg _ := up A.toGaussianGeometry (one i)
  opposite _ := (box_mid_identity_eq _ _).trans (opposite _ _)
  pp x y := by
    rw [ite_eq_left (Subsingleton.elim _ _),matrix_eq_pow,
      (matrix_identity_prod_mk_left_hn (opposite _ _)).1,
      unit _ (show (one i).Nonempty from Finset.singleton_nonempty _),one_pow]
  pn x y := by
    rw [ite_eq_left (Subsingleton.elim _ _),matrix_identity,
      (matrix_identity_prod_mk_left_hn (opposite _ _)).2.1,
      unit _ (show (one i).Nonempty from Finset.singleton_nonempty _),one_pow]
  nn x y := by
    rw [ite_eq_left (Subsingleton.elim _ _),matrix_eq_pow,
      unit _ (show (one i).Nonempty from Finset.singleton_nonempty _),one_pow]

theorem failure (h : i ≠ j) :
    Marked A.toGaussianGeometry (point A i j) ∧
    residual (reversed A i) (point A i j) = 0 ∧
    ¬balances (reversed A i) (point A i j) ∧
    point A i j ∉ Set.range (reversed A i).embed := by
  have hn : ¬ balances (reversed A i) (point A i j) := by
    intro e
    have hh := e ()
    simp [reversed,opposite_reading A h,right_angle A h] at hh
  refine ⟨genuine A i j,?_,hn,fun he => hn (((criterion _ _).mp he).1)⟩
  simp [residual,reversed,norm_one A h,opposite_reading A h]

end LocalHilbert.Shear
