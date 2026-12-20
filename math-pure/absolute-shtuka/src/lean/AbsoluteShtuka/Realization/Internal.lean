module

public import AbsoluteShtuka.Realization.LocalRebuild

@[expose] public section


/- Intrinsic minimality: no smaller simultaneous complete distinguished
   domain, lattice class or closed class survives inside the constructed T. -/
noncomputable section
namespace AbsoluteShtuka.Realization.Domain
open ArithmeticProofFramework ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem Filter Topology
open scoped ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1400000
variable (T : ClosedSubmoduleSystem) {i : Type} [Fintype i]

theorem closed_image (V : Set ((model T).Sub i)) (h : IsClosed V) :
    IsClosed (up T '' V) := by
  have iso : Isometry (fun X : (model T).Sub i => up T X) := fun _ _ => rfl
  exact iso.isClosedEmbedding.isClosedMap V h

def embed (D : Family (model T)) : Family T where
  parts j _ := up T '' D.parts j
  linear := by
    constructor
    · intro j _
      exact ⟨⊥,D.linear.bot j,rfl⟩
    · rintro _ _ _ _ ⟨X,h,rfl⟩ ⟨Y,k,rfl⟩
      exact ⟨_,D.linear.inf h k,rfl⟩
    · rintro _ _ _ _ ⟨X,h,rfl⟩ ⟨Y,k,rfl⟩
      exact ⟨_,D.linear.sup h k,rfl⟩
    · rintro _ _ _ _ t _ ⟨X,h,rfl⟩
      exact ⟨_,D.linear.map t h,rfl⟩
    · rintro _ _ _ _ t _ ⟨X,h,rfl⟩
      exact ⟨_,D.linear.comap t h,rfl⟩
  contains j _ X h := ⟨pack T X ((least T).contains j h),D.contains j h,rfl⟩
  closed j _ := closed_image T _ (D.closed j)

theorem no_domain (D : Family (model T)) (j) [Fintype j] : D.parts j = Set.univ := by
  refine Set.eq_univ_of_forall fun X => ?_
  obtain ⟨Y,h,e⟩ := Set.mem_iInter.mp (mem T X) (embed T D)
  exact inject T e ▸ h

def imageL (R : Sublattice ((model T).Sub i)) : Sublattice (T.Sub i) where
  carrier := up T '' (↑R : Set ((model T).Sub i))
  supClosed' := by
    rintro _ ⟨X,h,rfl⟩ _ ⟨Y,k,rfl⟩
    exact ⟨_,R.sup_mem h k,rfl⟩
  infClosed' := by
    rintro _ ⟨X,h,rfl⟩ _ ⟨Y,k,rfl⟩
    exact ⟨_,R.inf_mem h k,rfl⟩

variable {T}
theorem image_closed (R : LocalCore.Pair (model T))
    (A : ℕ → T.Sub i) (B : T.Sub i) (h : ∀ n, A n ∈ imageL T (R.lat i))
    (e : Tendsto (fun n => T.rel (A n) B + T.rel B (A n)) atTop (𝓝 0)) :
    B ∈ imageL T (R.lat i) := by
  choose X hx ex using h
  have memB : B ∈ parts T i := ((least T).closed i).mem_of_tendsto (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr e)
    (Eventually.of_forall fun n => ex n ▸ mem T (X n))
  let Y := pack T B memB
  refine ⟨Y,R.closed X Y hx ?_,rfl⟩
  simp_rw [← ex] at e
  exact e

theorem image_limit (R : LocalCore.Pair (model T)) (A : ℕ → T.Sub i)
    (h : ∀ n, A n ∈ imageL T (R.lat i)) (e : ∀ n, A n = T.subInProof n (A (n+1))) :
    ∃ X ∈ imageL T (R.cl i), ∀ n : ℕ, T.subInProof n X = A n := by
  choose X hx ex using h
  have d : ∀ n : ℕ, X n = (model T).subInProof n (X (n+1)) := by
    intro n
    apply inject T
    refine (ex n).trans ((e n).trans ?_)
    rw [← ex (n+1)]
    exact (approx T n _).symm
  obtain ⟨Y,m,u⟩ := R.limit X hx d
  exact ⟨_,⟨Y,m,rfl⟩,fun n => (approx T n Y).symm.trans ((congrArg (up T) (u n)).trans (ex n))⟩

#print axioms no_domain
#print axioms image_closed
#print axioms image_limit
end AbsoluteShtuka.Realization.Domain
