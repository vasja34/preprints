module

public import AbsoluteShtuka.Realization.Language

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Realization
open AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Query AbsoluteShtuka.Ranks.Hull ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem moves {A : ArithmeticGaussianGeometry} (g : renamingGroup MixedAlphabetIndex) {U : (A.res p).M.Sub ι}
    (h : U ∈ Core A p ι) : ((A.res p).act.hom g).app ι U ∈ Core A p ι := by
  obtain ⟨q,rfl⟩ := h
  refine ⟨{q with space := (A.act.hom g).app q.vars q.space},?_⟩
  dsimp only [value]
  rw [Hom.app_map,Hom.app_identity,Hom.app_comap,Hom.app_eq_bot,A.red_act]

theorem eliminate {U : (canon.res p).M.Sub ι} (h : Made canon p U) :
    U ∈ Core canon p ι := by
  have s := AbsoluteShtuka.Realization.stable (A:=canon) (p:=p)
  induction h with
  | red S => exact ⟨label _ _ S,label_value S⟩
  | step x a =>
    rw [normalized_step]
    exact ⟨label _ _ _,label_value _⟩
  | zero i => exact s.bot i
  | meet _ _ i j => exact s.inf i j
  | join _ _ i j => exact s.sup i j
  | image t _ i => exact s.map t i
  | pre t _ i => exact s.comap t i
  | move g _ i => exact moves g i

theorem whole : Function.Surjective (realize (A:=canon) (p:=p) (ι:=ι)) := by
  intro U
  change U ∈ Set.range (realize (A:=canon) (p:=p) (ι:=ι))
  rw [closure_eq,Metric.mem_closure_iff]
  intro ε he
  obtain ⟨V,h,d⟩ := canon_dense p ι U ε he
  exact ⟨V,eliminate h,d⟩

abbrev Subspace (p : Nat.Primes) (ι : Type) := (canon.res p).M.Sub ι

def model (p : Nat.Primes) (ι : Type) [Fintype ι] : C canon p ι ≃ Subspace p ι :=
  Equiv.ofBijective realize ⟨(iso_real (A:=canon) (p:=p) (ι:=ι)).injective, whole⟩

def frobeniusPermutation (p : Nat.Primes) (ι : Type) [Fintype ι] : Equiv.Perm (Subspace p ι) :=
  ((model p ι).symm.trans (phi canon_rank p ι)).trans (model p ι)

theorem eval_frobenius (x : C canon p ι) : frobeniusPermutation p ι (realize x) = realize (phi canon_rank p ι x) := by
  change model p ι (phi canon_rank p ι ((model p ι).symm (model p ι x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem full_isometry (p : Nat.Primes) (ι : Type) [Fintype ι] : Isometry (frobeniusPermutation p ι) := by
  apply Isometry.of_dist_eq
  intro U V
  obtain ⟨x,rfl⟩ := whole U
  obtain ⟨y,rfl⟩ := whole V
  have i := iso_real (A:=canon) (p:=p) (ι:=ι)
  rw [eval_frobenius,eval_frobenius,i.dist_eq,i.dist_eq,(iso_phi canon_rank (p:=p) (ι:=ι)).dist_eq]

theorem full_order (U V : Subspace p ι) : frobeniusPermutation p ι U ≤ frobeniusPermutation p ι V ↔ U ≤ V := by
  obtain ⟨x,rfl⟩ := whole U
  obtain ⟨y,rfl⟩ := whole V
  rw [eval_frobenius,eval_frobenius,order_action]

theorem full_fixed (p : Nat.Primes) (S : canon.M.Sub ι) :
    frobeniusPermutation p ι (canon.red p S) = canon.red p S := by
  obtain ⟨x,hx,e⟩ := fixed (p:=p) canon_rank S
  rw [← hx,eval_frobenius,e]

theorem full_matrix (t : Matrix κ ι (AlgebraicClosureZMod p)) (U : Subspace p ι) :
    frobeniusPermutation p κ (U.map t) = (frobeniusPermutation p ι U).map (t.map (sigma p)) := by
  obtain ⟨x,rfl⟩ := whole U
  rw [← image_actual,eval_frobenius,coefficient_action,image_actual,eval_frobenius]

def liftSubspace (U : Subspace p ι) := lift canon_rank ((model p ι).symm U)

theorem full_inj (p : Nat.Primes) (ι : Type) [Fintype ι] : Function.Injective (liftSubspace (p:=p) (ι:=ι)) :=
  (lift_inj canon_rank).comp (model p ι).symm.injective

theorem eval_lift (x : C canon p ι) : liftSubspace (realize x) = lift canon_rank x := by
  change lift canon_rank ((model p ι).symm (model p ι x)) = _
  rw [Equiv.symm_apply_apply]

theorem full_vectors (U : Subspace p ι) (z : ι → Space canon p) :
    (fun i => operator canon p (z i)) ∈ liftSubspace (frobeniusPermutation p ι U) ↔ z ∈ liftSubspace U := by
  obtain ⟨x,rfl⟩ := whole U
  rw [eval_frobenius,eval_lift,eval_lift]
  exact intertwine canon_rank x z

theorem full_image (t : Matrix κ ι (AlgebraicClosureZMod p)) (U : Subspace p ι) :
    (liftSubspace U).map (arithmeticAction (Space canon p) t) = liftSubspace (U.map t) := by
  obtain ⟨x,rfl⟩ := whole U
  rw [← image_actual,eval_lift,eval_lift,lift_matrix]

#print axioms moves
#print axioms eliminate
#print axioms whole
#print axioms full_isometry
#print axioms full_order
#print axioms full_fixed
#print axioms full_matrix
#print axioms full_inj
#print axioms full_vectors
#print axioms full_image
end AbsoluteShtuka.Realization
