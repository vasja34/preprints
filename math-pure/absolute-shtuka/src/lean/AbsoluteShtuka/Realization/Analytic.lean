module

public import AbsoluteShtuka.Realization.Nucleus
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.TendstoGtAtTop
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PartitionPathNorm

@[expose] public section


/- Explicit laws use two independent standard normals and arbitrary replication data. -/
noncomputable section
namespace AbsoluteShtuka.Realization.Spec
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.RadialMetricAction
open scoped NNReal
open ProbabilityTheory
abbrev Sites := Finset MixedAlphabetIndex
abbrev Good (x : Path) := ∃ I, x.IsFiltrationOn I
abbrev Perm := renamingGroup MixedAlphabetIndex
abbrev choosePath (I : Sites) := PartitionPath.F (coordinatePartition I)
def gaussian (u v w a b : ℝ) : ℝ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).real {z | a ≤ u * z.1 ∧ b ≤ v * z.1 + w * z.2}

structure Replication (m : ℕ) where
  block : Fin m → Sites
  split : Pairwise fun i j => Disjoint (block i) (block j)
  count : Fin m → ℕ
  positive : ∀ i, 0 < count i
  relabel : ∀ i, Fin (count i) → Perm
  copy : ∀ i, Fin (count i) → Sites
  inside : ∀ i j, SamplePartition.move (relabel i j).1 (coordinatePartition (block i)) = coordinatePartition (copy i j)
  outside : ∀ i j, SamplePartition.move (relabel i j).1 (outsidePartition (block i)) = outsidePartition (copy i j)
  independent : Pairwise fun a b : Σ i, Fin (count i) => Disjoint (copy a.1 a.2) (copy b.1 b.2)

@[instance_reducible] def total {m} (x : Fin m → Path) : Path := (List.ofFn x).foldr PartitionPath.add PartitionPath.zero
@[instance_reducible] def replicate {m} (c : Replication m) (x : Fin m → Path) : Path :=
  total fun i => (total fun j => (x i).move (c.relabel i j).1).dilate (1 / Real.sqrt (c.count i))

variable {K : Type} [Field K]
structure Observations (K : Type) [Field K] where
  space : FiniteMassSubmoduleSystem.{0} K
  cut : Path → space.F
  permute : SubmoduleSystem.Action Perm space.toSubmoduleSystem

def observe (G : GaussianGeometry K) : Observations K := ⟨G.M,G.F,G.act⟩

structure Laws (G : Observations K) : Prop where
  mass : G.space.mass = 1
  invariant : ∀ g ι [Fintype ι] (S : G.space.Sub ι), rank (M:=G.space)
    ((G.permute.hom g).app ι S) = rank S
  O1 : ∀ (g : Perm) x a, Good x →
    (G.permute.hom g).app Unit ((G.cut x).step a) = (G.cut (x.move g.1)).step a
  O2 : ∀ (I : Sites) (x y : Path), PartitionPath.OnCommonChain I x y →
    ∃ u v w : ℝ, u^2 = x.norm^2 ∧ u*v = PartitionPath.entropyProfilePairing I x y ∧ v^2 + w^2 = y.norm^2 ∧
      ∀ a b, rank (M:=G.space) ((G.cut x).step a ⊓ (G.cut y).step b) = gaussian u v w a b
  O3 : ∀ x y, Good x → Good y → ∃ u v w : ℝ, ∀ a b,
    rank (M:=G.space) ((G.cut x).step a ⊓ (G.cut y).step b) = gaussian u v w a b
  O4 : ∀ (s : ℝ≥0) x, 0 < s → Good x → G.cut (x.dilate s) = s • G.cut x
  O5 : ∀ I J (x y : Path), x.IsFiltrationOn I → y.IsFiltrationOn J → Disjoint I J →
    G.cut (x.add y) = G.cut x ⊞₂ G.cut y
  O6 : ∀ (s : ℝ≥0) I (x y : Path), x.IsFiltrationOn I → y.IsFiltrationOn I →
    G.cut (x.lift s I) = (s • G.cut (choosePath I)) ⊞₂ G.cut x ∧
    dist (G.cut (x.lift s I)) (G.cut (y.lift s I)) = dist (G.cut x) (G.cut y)
  O7 : ∀ {m} (c : Replication m) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ K) (x : κ → Fin m → Path) (a : κ → ℝ),
    (∀ i j, (x i j).IsFiltrationOn (c.block j)) →
    rank (M:=G.space) (⨆ i, Sub.columnImage (fun j => v j i)
      ((G.cut (replicate c (x i))).step (a i))) =
    rank (M:=G.space) (⨆ i, Sub.columnImage (fun j => v j i)
      ((G.cut (total (x i))).step (a i)))

theorem analytic (G : GaussianGeometry K) : Laws (observe G) where
  mass := G.mass
  invariant := G.rank_act
  O1 := G.act_step_eq_step_move
  O2 := by
    intro I x y h
    have cs := PartitionPath.entropy_pairing_sq_le h.1 h.2.1
    rw [← h.1.norm_eq_valuation_bound, ← h.2.1.norm_eq_valuation_bound] at cs
    obtain ⟨hu,hv,hw⟩ := CongrDistLimUnderTheory.covariance_sqrt_factorization (sq_nonneg _) (sq_nonneg _) cs
    exact ⟨_,_,_,hu,hv,hw,G.chain I x y ⟨I,h.1⟩ ⟨I,h.2.1⟩ h _ _ _
      (hu.trans h.1.norm_eq_valuation_bound) hv (hw.trans h.2.1.norm_eq_valuation_bound)⟩
  O3 := G.normal
  O4 s x hs := G.scale s x hs.ne'
  O5 := G.add
  O6 s I x y hx hy := ⟨G.lift s I x hx,G.dist_lift s I x y hx hy⟩
  O7 c _ _ _ _ v x a hx := G.power
    ⟨c.block,c.split,c.count,c.positive,c.relabel,c.copy,c.inside,c.outside,c.independent⟩ v x a hx

#print axioms analytic
end AbsoluteShtuka.Realization.Spec
