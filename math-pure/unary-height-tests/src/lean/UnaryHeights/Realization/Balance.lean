module

public import UnaryHeights.Realization.Forced

@[expose] public section

noncomputable section
namespace IntegralRealization.Balance
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.InfAssocFromRowsTheory Matrix
open scoped ENNReal
variable {ι κ : Type} [Fintype ι] [Fintype κ] (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι)

def equations [DecidableEq κ] : A.M.Sub (κ ⊕ ι) :=
  ((⊤ : A.M.Sub κ).directSum S) ⊓ Sub.comap (intMatrixCast ℚ (fromCols (pI p κ) t)) ⊥

-- The projection on the second summand recovers exactly the residual kernel.
theorem solve [DecidableEq κ] [DecidableEq ι] :
    (A.red p (equations A p t S)).map (intMatrixCast _ (sndZ κ ι)) =
      A.red p S ⊓ Sub.comap (intMatrixCast _ t) ⊥ := by
  let a := fromCols (pI p κ) t
  let D : A.M.Sub (κ ⊕ ι) := (⊤ : A.M.Sub κ).directSum S
  let K := equations A p t S
  let q := sndZ κ ι
  let U := (A.red p K).map (intMatrixCast _ q)
  have image : K.map (intMatrixCast ℚ q) = S := by
    unfold K equations q sndZ
    rw [int_matrix_cast_from_cols,int_matrix_cast_from_cols,int_matrix_cast_zero,int_matrix_cast_one,MatrixDegreeCalculus.snd_direct_sum_inf_ker,p_i_id,inf_eq_left]
    exact comap_submodule_iff_s_identity.mp le_top
  have e := (A.map_red_le_and_rel_le p q K).2
  rw [image] at e
  have g := mono_identity (intMatrixCast (AlgebraicClosureZMod p) q) (A.red_bound p a D ⊥)
  change U ≤ _ at g
  unfold a D q sndZ at g
  rw [A.red_directSum,A.red_eq_bot,int_matrix_cast_from_cols,int_matrix_cast_from_cols,int_matrix_cast_zero,int_matrix_cast_one,
    MatrixDegreeCalculus.snd_direct_sum_inf_ker,p_i_zero,matrix_eq_bot] at g
  have hlocal : (A.realize p K).map q =
      A.realize p S ⊓ Sub.comap t ((A.realize p (⊤ : A.M.Sub κ)).map (pI p κ)) := by
    unfold K equations q sndZ
    rw [A.realize_inf_comap,A.sub_eq_bot,A.realize_directSum,MatrixDegreeCalculus.snd_direct_sum_inf_ker]
  rw [hlocal,(A.pl p).T.rel_inf,← RelAddEdistTheory.rel_map_comap,← (exact_pair A p t S ⊤ le_top).2] at e
  refine eq_of_le_of_rank_ge (M := (A.res p).M) g ?_
  have hU : U ≤ A.red p S := g.trans inf_le_left
  change (A.res p).M.rel (A.red p S) U ≤ _ at e
  rw [rel_eq_enn_real_lattice_system,rel_eq_enn_real_lattice_system,RealValuedLattice.rel,RealValuedLattice.rel,inf_eq_right.mpr hU,inf_bot_eq,
    sub_card_eq,sub_card_eq,sub_card_eq,sub_card_eq,FiniteMassSubmoduleSystem.rank_bot,sub_zero] at e
  have n : 0 ≤ FiniteMassSubmoduleSystem.rank (M := (A.res p).M) ((A.red p S).map (intMatrixCast _ t)) := by
    exact ENNReal.toReal_nonneg
  have k := (ENNReal.ofReal_le_ofReal_iff n).mp e
  have eq := rank_eq_rank_map_add_rank_inf_ker (intMatrixCast (AlgebraicClosureZMod p) t) (A.red p S)
  change _ ≤ FiniteMassSubmoduleSystem.rank (M := (A.res p).M) U
  linarith

theorem balance [DecidableEq κ] [DecidableEq ι] :
    localRank A p t S + localRank A p (sndZ κ ι) (equations A p t S) = rank S := by
  rw [← forced,← forced]
  unfold ztest test
  rw [solve,← rank_eq_rank_map_add_rank_inf_ker, A.rank_red]

variable (B : ArithmeticGaussianGeometry) (f : A.M.toSubmoduleSystem.Hom B.M.toSubmoduleSystem)
  (hf : SubAppCondition (M := A.M) (N := B.M) f)

-- T_A and T_B may differ. Only a rational comparison is given.
def Dominates : Prop :=
  ∀ (i k : Type) [Fintype i] [Fintype k] [DecidableEq k] (X : A.M.Sub (i ⊕ k)),
    A.toGaussianGeometry.IsStepGenerated X →
    localRank A p (sndZ i k) X ≤ localRank B p (sndZ i k) (f.app _ X)

def Coincide : Prop := ∀ {i k : Type} [Fintype i] [Fintype k]
    (v : Matrix k i (AlgebraicClosureZMod p)) (X : A.M.Sub i),
    test A p v X = test B p v (f.app _ X)

include hf in
theorem all_integer (h : Dominates A p B f) :
    localRank A p t S ≤ localRank B p t (f.app ι S) := by
  classical
  rw [← forced,← forced]
  by_contra! ne
  obtain ⟨T,ht,d⟩ := A.dense ι S _ (half_pos (sub_pos.mpr ne))
  have g := h ι κ (T.map (intMatrixCast ℚ (fromRows 1 t))) (SubmoduleSystem.GeneratedBy.map _ ht)
  rw [← forced,← forced,Hom.app_map,graph_test,graph_test] at g
  have u (C : ArithmeticGaussianGeometry) (V W : C.M.Sub ι) :
      |ztest C p t V - ztest C p t W| ≤ RealValuedLattice.rankDistance V W := stable C p _ V W
  have i := u A S T
  have j := u B (f.app _ S) (f.app _ T)
  rw [hf.rank_distance_app] at j
  linarith [le_abs_self (ztest A p t S - ztest A p t T),
    neg_le_abs (ztest B p t (f.app _ S) - ztest B p t (f.app _ T))]

include hf in
theorem opposite [DecidableEq ι] [DecidableEq κ] :
    localRank B p t (f.app ι S) - localRank A p t S =
      localRank A p (sndZ κ ι) (equations A p t S) -
      localRank B p (sndZ κ ι) (f.app _ (equations A p t S)) := by
  have e : f.app _ (equations A p t S) = equations B p t (f.app ι S) := by
    rw [equations,equations,Hom.app_identity,Hom.app_direct_sum,Hom.app_eq_top,Hom.app_comap,Hom.app_eq_bot]
  rw [e]
  have a := balance A p t S
  have b := balance B p t (f.app ι S)
  rw [hf] at b
  linarith

include hf in
theorem rigid (h : Dominates A p B f) :
    localRank A p t S = localRank B p t (f.app ι S) := by
  classical
  have e := opposite A p t S B f hf
  have d := all_integer A p (sndZ κ ι) (equations A p t S) B f hf h
  exact le_antisymm (all_integer A p t S B f hf h) (by linarith)

include hf in
theorem criterion (ha : RankConstruction.FixedRanks A) (hb : RankConstruction.FixedRanks B) :
    Dominates A p B f ↔ Coincide A p B f := by
  constructor
  · intro h i k _ _ v X
    obtain ⟨d,hd,u,e⟩ := descend p v
    apply mul_left_cancel₀ (show (d : ℝ) ≠ 0 by positivity)
    rw [← e A ha,← e B hb,forced,forced,rigid A p _ _ B f hf h,Hom.app_eq_sub]
  · intro h i k _ _ _ X _
    rw [← forced,← forced]
    exact (h _ X).le

open RankConstruction RankConstruction.Hull GaussianModel RealValuedLattice
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
def NormAt (C : ArithmeticGaussianGeometry) (l : Nat.Primes) : Prop :=
  ∀ x b, C.red l ((C.F x).step b) = ((C.res l).F x).step b

abbrev Layer (C : ArithmeticGaussianGeometry) (l : Nat.Primes) (i : Type) := (C.res l).M.Sub i

def send (q : Query A p ι) : Query B p ι :=
  {vars := q.vars, eqs := q.eqs, space := f.app _ q.space, out := q.out, eqn := q.eqn}

theorem rank (h : Coincide A p B f) (q : Query A p ι) :
    FiniteMassSubmoduleSystem.rank (M := (B.res p).M) (send A p B f q).value =
    FiniteMassSubmoduleSystem.rank (M := (A.res p).M) q.value := by
  unfold Query.value
  rw [sub_eq_matrix,sub_eq_matrix]
  exact congrArg₂ (· - ·) (h (fromRows q.out q.eqn) q.space).symm (h q.eqn q.space).symm

theorem distance (h : Coincide A p B f) (q k : Query A p ι) :
    dist (send A p B f q).value (send A p B f k).value = dist q.value k.value := by
  have b := rank A p B f h (q.combine k)
  have e : send A p B f (q.combine k) = (send A p B f q).combine (send A p B f k) := by
    dsimp only [send, Query.combine]
    erw [Hom.app_direct_sum]
  rw [e,Query.value_combine,Query.value_combine] at b
  have law := rank_sup_add_rank_inf (M := (B.res p).M) (send A p B f q).value (send A p B f k).value
  rw [b,rank A p B f h,rank A p B f h] at law
  change rankDistance (L := Layer B p ι) _ _ = rankDistance (L := Layer A p ι) _ _
  simp only [rankDistance,sub_card_eq,b]
  linarith [rank_sup_add_rank_inf (M := (A.res p).M) q.value k.value]

variable (ga : Generated A p) (na : NormAt A p) (gb : Generated B p) (nb : NormAt B p)
    (sur : ∀ i [Fintype i], Function.Surjective (f.app i))

include ga na in
theorem dense_source (i : Type) [Fintype i] :
    DenseRange (Query.value (A := A) (p := p) (κ := i)) := by
  intro U
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨V,h,d⟩ := ga i U ε he
  exact ⟨V,eliminate na h,d⟩

include gb nb sur in
theorem dense_target (i : Type) [Fintype i] :
    DenseRange (fun q : Query A p i => (send A p B f q).value) := by
  intro U
  refine closure_mono ?_ (dense_source B p gb nb i U)
  rintro _ ⟨q,rfl⟩
  obtain ⟨X,hX⟩ := sur _ q.space
  refine ⟨{vars := q.vars,eqs := q.eqs,space := X,out := q.out,eqn := q.eqn},?_⟩
  simp only [send,hX]

def Matches (i : Type) [Fintype i] (m : Layer A p i → Layer B p i) : Prop :=
  Isometry m ∧ Function.Surjective m ∧
    ∀ q : Query A p i, m q.value = (send A p B f q).value

include hf ga na gb nb sur in
theorem across (ha : FixedRanks A) (hb : FixedRanks B) :
    Dominates A p B f ↔ ∀ i [Fintype i], ∃! m, Matches A p B f i m := by
  rw [criterion A p B f hf ha hb]
  constructor
  · intro h i _
    exact reconstruct _ _ (dense_source A p ga na i) (dense_target A p B f gb nb sur i)
      (distance A p B f h)
  · intro h i k _ _ t X
    classical
    let q : Query A p k := {vars := i,eqs := i,space := X,out := t,eqn := 0}
    let r : Query A p k := {vars := i,eqs := i,space := X,out := 0,eqn := 0}
    obtain ⟨m,⟨iso,_,val⟩,-⟩ := h k
    have e := iso.dist_eq r.value q.value
    rw [val,val] at e
    dsimp only [send,q,r,Query.value] at e
    simp only [Sub.comap_submodule_eq_top,inf_top_eq,Sub.matrix_eq_bot,GaussianModel.dist_zero] at e
    exact e.symm

end IntegralRealization.Balance
