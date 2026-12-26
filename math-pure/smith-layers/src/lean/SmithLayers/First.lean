module

public import AbsoluteShtuka.Realization.FirstLayer
public import SmithLayers.NamedStep

@[expose] public section

noncomputable section
namespace SmithLayers.Observer
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Measure
open scoped ENNReal

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {I J L : Type}
  [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]

def reading (D : Data) (p : Nat.Primes) (t : Matrix J I ℤ) (S : D.q.M.Sub I) :=
  dim (D.special p).M ((D.red p S).map (intMatrixCast (AlgebraicClosureZMod p) t))

def disk (p : Nat.Primes) (J : Type) [DecidableEq J] := mulId J (p.val : ℤ)

include h

omit [DecidableEq I] [DecidableEq J] in
theorem first (t : Matrix J I ℤ) (S : D.q.M.Sub I) :
    reading D p t S = (D.T p).rel ((D.sp p S).map t) (floorAt D p J 1) := by
  rw [floorAt,Nat.cast_one]
  exact AbsoluteShtuka.Realization.exact_size (AbsoluteShtuka.Correspondence.pack D h) p t S

omit [DecidableEq I] [DecidableEq J] in
theorem local_inclusion (t : Matrix J I ℤ) (S : D.q.M.Sub I) (W : D.q.M.Sub J)
    (a : S.map (intMatrixCast ℚ t) ≤ W) :
    (D.sp p S).map t ≤ D.sp p W := by
  rw [Sub.comap_submodule_iff,← inf_eq_left, ← (h.places p).pullback,
    inf_eq_left.mpr (Sub.comap_submodule_iff.mp a)]

omit [DecidableEq I] in
theorem inside_mark (t : Matrix J I ℤ) (S : D.q.M.Sub I) (W : D.q.M.Sub J)
    (a : S.map (intMatrixCast ℚ t) ≤ W) :
    reading D p t S = (D.T p).rel ((D.sp p S).map t) ((D.sp p W).map (disk p J)) := by
  rw [first h p]
  apply (D.T p).rel_identity_anti
  have e := step_scale h p ((h.places p).pure W).1 1
  rw [pow_one,← ((h.places p).pure W).2.2 _ (Nat.cast_nonneg _)] at e
  rw [disk,e,← inf_assoc,inf_eq_left.mpr (local_inclusion h p t S W a)]
  rfl

omit [DecidableEq I] in
theorem bounds (t : Matrix J I ℤ) (S : D.q.M.Sub I) (W : D.q.M.Sub J)
    (a : S.map (intMatrixCast ℚ t) ≤ W) :
    let X := (D.sp p S).map t
    let B := D.sp p W
    let H := B.map (disk p J)
    dim (D.special p).M (D.red p W) - reading D p t S = (D.T p).rel B (H ⊔ X) ∧
    reading D p t S = (D.T p).rel X H := by
  refine ⟨?_,inside_mark h p t S W a⟩
  rw [reduction_dim h]
  have u := inside_mark h p t S W a
  have v : (D.sp p W).map (disk p J) ≤ D.sp p W := by
    have b := step_scale h p ((h.places p).pure W).1 1
    rw [pow_one] at b
    rw [disk,b]
    exact (D.T p).scale_le _ (Nat.cast_nonneg _) _ ((h.places p).pure W).1
  have b := (D.T p).rel_add (le_sup_left :
    (D.sp p W).map (disk p J) ≤ _ ⊔ (D.sp p S).map t)
    (sup_le v (local_inclusion h p t S W a))
  rw [(D.T p).rel_sup_left,← u] at b
  have r := inside_mark h p (1 : Matrix J J ℤ) W W
    (by rw [cast_id,Sub.matrix_eq_s])
  rw [first h p,Sub.matrix_eq_s,above h,Nat.cast_one,one_mul] at r
  rw [← r] at b
  rw [b, ENNReal.add_sub_cancel_right (show reading D p t S ≠ ∞ from dim_finite _ _)]



def last (J I : Type) [DecidableEq I] : Matrix I (J ⊕ I) ℤ := Matrix.fromCols 0 1

def equation (D : Data) (W : D.q.M.Sub J) (S : D.q.M.Sub I)
    (u : Matrix L J ℤ) (t : Matrix L I ℤ) :=
  W.directSum S ⊓ (⊥ : D.q.M.Sub L).comap (intMatrixCast ℚ (Matrix.fromCols u t))

omit h [Fintype I] [Fintype J] [DecidableEq J] in
theorem last_cast (R : Type) [CommRing R] :
    intMatrixCast R (last J I) = Matrix.fromCols (0 : Matrix I J R) (1 : Matrix I I R) := by
  rw [last,cast_cols,cast_id,InfAssocFromRowsTheory.int_matrix_cast_zero]

omit [DecidableEq J] [DecidableEq L] in
theorem equation_local (W : D.q.M.Sub J) (S : D.q.M.Sub I)
    (u : Matrix L J ℤ) (t : Matrix L I ℤ) :
    (D.sp p (equation D W S u t)).map (last J I) =
      D.sp p S ⊓ ((D.sp p W).map u).comap t := by
  rw [equation,(h.places p).pullback,sp_zero h,(h.places p).direct,last,
    MatrixDegreeCalculus.snd_direct_sum_inf_ker]

def prepared (D : Data) (p : Nat.Primes) (W : D.q.M.Sub J) (S : D.q.M.Sub I)
    (t : Matrix J I ℤ) := equation D W S (disk p J) t

theorem prepared_rational (t : Matrix J I ℤ) (S : D.q.M.Sub I) (W : D.q.M.Sub J)
    (a : S.map (intMatrixCast ℚ t) ≤ W) :
    (prepared D p W S t).map (intMatrixCast ℚ (last J I)) = S := by
  rw [prepared,equation,last_cast,cast_cols,MatrixDegreeCalculus.snd_direct_sum_inf_ker]
  have r : W.map (intMatrixCast ℚ (disk p J)) = W :=
    AbsoluteShtuka.Ranks.rational_image (AbsoluteShtuka.Correspondence.pack D h) _ W
      (Int.natCast_ne_zero.mpr p.2.ne_zero)
  rw [r,inf_eq_left.mpr (Sub.comap_submodule_iff.mp a)]

theorem prepared_upper (t : Matrix J I ℤ) (S : D.q.M.Sub I) (W : D.q.M.Sub J) :
    (D.red p (prepared D p W S t)).map (intMatrixCast (AlgebraicClosureZMod p) (last J I)) ≤
      D.red p S ⊓ (⊥ : (D.special p).M.Sub J).comap (intMatrixCast _ t) := by
  suffices u : ∀ (A : ArithmeticGaussianGeometry) (X : A.M.Sub J) (Y : A.M.Sub I),
      (A.red p (X.directSum Y ⊓ (⊥ : A.M.Sub J).comap
        (intMatrixCast ℚ (Matrix.fromCols (disk p J) t)))).map
          (intMatrixCast (AlgebraicClosureZMod p) (last J I)) ≤
        A.red p Y ⊓ (⊥ : (A.res p).M.Sub J).comap (intMatrixCast _ t) from
    u (AbsoluteShtuka.Correspondence.pack D h) W S
  intro A X Y
  have e := Sub.mono_identity (intMatrixCast (AlgebraicClosureZMod p) (last J I))
    (A.red_bound p (Matrix.fromCols (disk p J) t) (X.directSum Y) ⊥)
  rw [A.red_directSum, A.red_eq_bot,last_cast,cast_cols (AlgebraicClosureZMod p),
    MatrixDegreeCalculus.snd_direct_sum_inf_ker,
    show intMatrixCast (AlgebraicClosureZMod p) (disk p J) = 0 from
      AbsoluteShtuka.Realization.disc_field p, Sub.matrix_eq_bot] at e
  rw [last_cast]
  exact e



omit h [DecidableEq I] in
theorem zero_interval {K : Type} [Field K] (M : FiniteMassSubmoduleSystem.{0} K)
    {X Y : M.Sub I} (e : Y ≤ X) (a : M.rel X Y = 0) : Y = X := by
  have c : dim M X = dim M Y := by rw [dim,M.rel_add bot_le e,a,zero_add]; rfl
  exact FiniteMassSubmoduleSystem.eq_of_le_of_rank_ge e (congrArg ENNReal.toReal c).le

theorem prepared_bound (t : Matrix J I ℤ) (S : D.q.M.Sub I) (W : D.q.M.Sub J)
    (a : S.map (intMatrixCast ℚ t) ≤ W) :
    (D.special p).M.rel (D.red p S)
      ((D.red p (prepared D p W S t)).map (intMatrixCast _ (last J I))) ≤ reading D p t S := by
  have e := ((h.reductions p).defect (last J I) (prepared D p W S t)).2
  rw [prepared_rational h p t S W a,prepared,equation_local h,
    (D.T p).rel_inf, ← image_rel, ← inside_mark h p t S W a] at e
  exact e

theorem prepared_kernel (t : Matrix J I ℤ) (S : D.q.M.Sub I) (W : D.q.M.Sub J)
    (a : S.map (intMatrixCast ℚ t) ≤ W) :
    (D.red p (prepared D p W S t)).map (intMatrixCast (AlgebraicClosureZMod p) (last J I)) =
      D.red p S ⊓ (⊥ : (D.special p).M.Sub J).comap (intMatrixCast _ t) := by
  have e := prepared_upper h p t S W
  have c := prepared_bound h p t S W a
  rw [(D.special p).M.rel_add e inf_le_left,(D.special p).M.rel_inf,← image_rel] at c
  refine zero_interval _ e (le_antisymm ?_ bot_le)
  apply (ENNReal.add_le_add_iff_left (show reading D p t S ≠ ∞ from dim_finite _ _)).mp
  rw [add_zero]
  exact c

theorem complementary_reading (t : Matrix J I ℤ) (S : D.q.M.Sub I) (W : D.q.M.Sub J)
    (a : S.map (intMatrixCast ℚ t) ≤ W) :
    reading D p t S + reading D p (last J I) (prepared D p W S t) = dim D.q.M S := by
  rw [reading,reading,prepared_kernel h p t S W a,← reduction_dim h p S,dim,dim,dim,
    image_rel,← (D.special p).M.rel_inf,← (D.special p).M.rel_add bot_le inf_le_left]


end SmithLayers.Observer
