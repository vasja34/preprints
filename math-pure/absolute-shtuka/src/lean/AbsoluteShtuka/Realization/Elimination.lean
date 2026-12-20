module

-- Elimination lemmas used by the second realization.
public import AbsoluteShtuka.Realization.Assembly

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Construction
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem Matrix AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull
variable {A : ArithmeticGaussianGeometry} {p : Nat.Primes} {ι κ : Type} [Fintype ι] [Fintype κ]

def Presented (C : ArithmeticGaussianGeometry) (l : Nat.Primes) {J : Type} [Fintype J]
    (U : (C.res l).M.Sub J) : Prop := ∃ q : Query C l J, q.value = U

theorem present_red (s : A.M.Sub ι) : Presented A p (A.red p s) := by
  classical
  refine ⟨{vars := ι, eqs := ι, space := s, out := 1, eqn := 0}, ?_⟩
  simp only [Query.value, Sub.comap_submodule_eq_top, inf_top_eq, Sub.matrix_eq_s]

theorem present_image (t : Matrix κ ι (AlgebraicClosureZMod p)) {U} (h : Presented A p U) :
    Presented A p (Sub.map t U) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨{vars := q.vars, eqs := q.eqs, space := q.space, out := t * q.out, eqn := q.eqn},
    (Sub.h_identity t q.out _).symm⟩

-- Eliminate both sets of witnesses with one extra row block.
theorem present_pull (t : Matrix κ ι (AlgebraicClosureZMod p)) {U V}
    (h : Presented A p U) (k : Presented A p V) :
    Presented A p (U ⊓ Sub.comap t V) := by
  classical
  obtain ⟨q,rfl⟩ := h
  obtain ⟨r,rfl⟩ := k
  let proj := fromCols (0 : Matrix q.vars r.vars (AlgebraicClosureZMod p)) (1 : Matrix q.vars q.vars (AlgebraicClosureZMod p))
  let E := fromRows (fromCols r.out (t * q.out)) (fromBlocks r.eqn 0 0 q.eqn)
  refine ⟨{vars := r.vars ⊕ q.vars, eqs := κ ⊕ r.eqs ⊕ q.eqs,
            space := r.space.directSum q.space, out := q.out * proj, eqn := E}, ?_⟩
  change ((A.red p (r.space.directSum q.space) ⊓ Sub.comap E ⊥).map (q.out * proj)) = _
  unfold E proj
  rw [A.red_directSum, Sub.ker_from_rows, ← inf_assoc, MatrixDegreeCalculus.direct_sum_inf_ker_blocks, ← Sub.h_identity,
    MatrixDegreeCalculus.snd_direct_sum_inf_ker, ← Sub.comap_eq_v, Sub.map_inf_comap]
  rfl

theorem present_meet {U V : (A.res p).M.Sub ι} (h : Presented A p U) (k : Presented A p V) :
    Presented A p (U ⊓ V) := by
  classical
  simpa only [Sub.comap_one] using present_pull (1 : Matrix ι ι (AlgebraicClosureZMod p)) h k

theorem present_pre (t : Matrix κ ι (AlgebraicClosureZMod p)) {V} (h : Presented A p V) :
    Presented A p (Sub.comap t V) := by
  simpa only [A.red_eq_top, top_inf_eq] using present_pull t (present_red (⊤ : A.M.Sub ι)) h

theorem present_move (g : renamingGroup MixedAlphabetIndex) {U : (A.res p).M.Sub ι} (h : Presented A p U) :
    Presented A p (((A.res p).act.hom g).app ι U) := by
  obtain ⟨q,rfl⟩ := h
  refine ⟨{q with space := (A.act.hom g).app _ q.space}, ?_⟩
  simp only [Query.value, Hom.app_map, Hom.app_identity, Hom.app_comap, Hom.app_eq_bot, A.red_act]

theorem eliminate (steps : ∀ (x : PartitionPath MixedAlphabetIndex) (a : ℝ),
    A.red p ((A.F x).step a) = ((A.res p).F x).step a)
    {U : (A.res p).M.Sub ι} (h : Made A p U) : Presented A p U := by
  induction h with
  | red s => exact present_red s
  | step x a => rw [← steps]; exact present_red _
  | zero i => rw [← A.red_eq_bot p]; exact present_red _
  | meet _ _ x y => exact present_meet x y
  | join _ _ x y =>
    obtain ⟨q,rfl⟩ := x
    obtain ⟨r,rfl⟩ := y
    exact ⟨q.combine r, q.value_combine r⟩
  | image t _ i => exact present_image t i
  | pre t _ i => exact present_pre t i
  | move g _ i => exact present_move g i

attribute [local instance] RealValuedLattice.metricSpaceInProof

theorem query_dense (p : Nat.Primes) (ι : Type) [Fintype ι] :
    DenseRange (Query.value (A := omega) (p := p) (κ := ι)) := by
  intro U
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨V,h,d⟩ := generated p ι U ε he
  exact ⟨V,eliminate (all_steps p) h,d⟩

#print axioms present_pull
#print axioms eliminate
#print axioms query_dense
end AbsoluteShtuka.Construction
