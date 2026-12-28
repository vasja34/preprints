module

public import PathFactorization.Times
public import AbsoluteShtuka.Results.Construction
public import PathFactorization.RankData

/-! Exact translation to the two support conventions of the numerical construction. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
open ArithmeticProofFramework.RenamingMemFinsetImageTheory
open scoped Classical NNReal

variable {I J : Support}

@[instance_reducible] def project (I : Support) (x : Label) : Chain (Word I) :=
  fun t => Setoid.comap (extendByZero I) (x.restrict I t)

@[instance_reducible] def extend (I : Support) (P : Chain (Word I)) : Label :=
  iocMemNhdsLE I (fun t => Setoid.comap (restrictImpl I) (P t))

theorem project_stair {x : Label} (hx : x.IsFiltrationOn I) : Stair (project I x) := by
  have h := of_apply_valuation_bound hx
  refine ⟨fun _ _ h' _ _ h'' => h.mono h' h'',h.of_applyInProof.map (Setoid.comap (extendByZero I)),?_,?_⟩
  · obtain ⟨t,ht⟩ := h.low
    refine ⟨t,eq_bot_iff.mpr ?_⟩
    intro i j hij
    have he : restrictImpl I (extendByZero I i) = restrictImpl I (extendByZero I j) := ht hij
    rw [restrict_eq_a,restrict_eq_a] at he
    exact he
  · obtain ⟨t,ht⟩ := h.high
    exact ⟨t,by rw [project,ht]; rfl⟩

theorem on_word (P : Chain (Word I)) (t : ℝ) :
    SamplePartition.IsSupportedOn (Setoid.comap (restrictImpl I) (P t)) I := by
  intro a b hab
  change P t (restrictImpl I a) (restrictImpl I b)
  rw [show restrictImpl I a = restrictImpl I b from hab]

theorem extend_on {P : Chain (Word I)} (h : Stair P) : (extend I P).IsFiltrationOn I := by
  apply PropextCondition.move_in_proof
  refine ⟨h.changes.map (Setoid.comap (restrictImpl I)),
    fun _ _ h' _ _ h'' => h.monotone h' h'',on_word P,?_,?_⟩
  · obtain ⟨t,ht⟩ := h.low
    exact ⟨t,by rw [ht]; exact le_rfl⟩
  · obtain ⟨t,ht⟩ := h.high
    exact ⟨t,by rw [ht]; rfl⟩

theorem project_extend (P : Chain (Word I)) : project I (extend I P) = P := by
  funext t
  unfold project extend
  rw [y_identity_ioc_mem_nhds_le_finite (on_word P)]
  exact Setoid.ext fun i j => by simp only [Setoid.comap_rel,restrict_eq_a]

theorem extend_project {x : Label} (hx : x.IsFiltrationOn I) : extend I (project I x) = x := by
  have he : (fun t => Setoid.comap (restrictImpl I) (project I x t)) = x.restrict I := by
    funext t
    let R := x.restrict I t
    have hr (a) : R (extendByZero I (restrictImpl I a)) a :=
      (of_apply_valuation_bound hx).on t (valuation_bound_restrict a)
    exact Setoid.ext fun i j => ⟨fun h => R.trans (R.symm (hr i)) (R.trans h (hr j)),
      fun h => R.trans (hr i) (R.trans h (R.symm (hr j)))⟩
  rw [extend,he,x_identity_ioc_mem_nhds_le_finite hx]

variable (B : GaussianGeometry ℚ)

/-- A single path on the fixed support, with arbitrary real transition scores. -/
def original (I : Support) : Set B.M.F := {z | ∃ x, x.IsFiltrationOn I ∧ B.F x = z}

/-- All finite supports, with no common upper bound on their size. -/
def allMarks : Set B.M.F := {z | ∃ x, x.IsFinitelySupportedFiltration ∧ B.F x = z}

theorem original_included (I : Support) : original B I ⊆ allMarks B := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,⟨I,hx⟩,rfl⟩

theorem original_conic (I : Support) : Conic (original B I) := by
  rintro _ ⟨x,hx,rfl⟩ c hc
  exact ⟨_,hx.dilate_of_pos (show (0:ℝ) < c from hc),B.scale c x hc.ne' ⟨I,hx⟩⟩

theorem original_zero (I : Support) : 0 ∈ original B I :=
  ⟨PartitionPath.zero,PartitionPath.aeval_iff_elim_inr,B.value_eq_zero_gaussian_geometry⟩

theorem marked_pairs {z u : B.M.F} (hz : z ∈ allMarks B) (hu : u ∈ allMarks B) :
    GaussianPair z u := by
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨y,hy,rfl⟩ := hu
  exact B.normal x y hx hy

theorem renaming_fixes (g : renamingGroup MixedAlphabetIndex)
    (hg : Renaming g.val J) (hd : Disjoint J I) :
    Fixes (original B I) (B.actFiltration g) := by
  refine ⟨B.isometry_in_proof_gaussian_geometry g,B.subgroup_equiv_nat_abs_eq g,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [B.move_identity g ⟨I,hx⟩,hx.move_eq_x hg hd]

end PathFactorization
