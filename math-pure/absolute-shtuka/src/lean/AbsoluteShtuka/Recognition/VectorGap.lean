module

public import AbsoluteShtuka.Realization.ProductMinimality
public import AbsoluteShtuka.Recognition.Fiber

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Recognition
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Realization
set_option maxHeartbeats 3200000

namespace Pair
open scoped ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
variable {R : Type} [CommRing R] {M N : Space R}
def fromHom (f : HomOf M N) (h : Full (M:=M) (N:=N) f) : Pair M N where
  link x y := f.app _ x = y
  zero i _ := f.app_eq_bot
  top i _ := f.app_eq_top
  meet := by rintro i _ _ _ _ _ rfl rfl;exact f.app_identity _ _
  join := by rintro i _ _ _ _ _ rfl rfl;exact f.app_sup _ _
  map := by rintro i j _ _ t _ _ rfl;exact f.app_map _ _
  pre := by rintro i j _ _ t _ _ rfl;exact f.app_comap _ _
  sum := by rintro i j _ _ _ _ _ _ rfl rfl;exact f.app_direct_sum _ _
  lim := by
    intro i _ x y a b e l k
    have iso : Isometry (f.app i) := fun u v => by
      rw [EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,← h.2 u v,← h.2 v u]
    have c := (iso.continuous.tendsto a).comp (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr l)
    have eq : f.app i ∘ x = y := funext e
    rw [eq] at c
    exact tendsto_nhds_unique c (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr k)
end Pair

namespace Carriers
open AbsoluteShtuka.Realization.Carriers
theorem lift_full (p : Nat.Primes) :
    Pair.Full (M:=Res Ω p) (N:=Res larger p) (AbsoluteShtuka.Realization.Carriers.send p) :=
  ⟨fun i _ => (comparison p i).bijective,fun x y => (rel_preserved p x y).symm⟩
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
theorem canon (p : Nat.Primes) :
    frobMark verified p = subspaceFrobenius p ∧ frobMark other p = action p := by
  have a := (verified.vector p).choose_spec.2.2.2.choose_spec
  have b := (other.vector p).choose_spec.2.2.2.choose_spec
  constructor
  · funext i _
    exact uniquely_determined (p:=p) (frobMark verified p) a.1 a.2.2.1 a.2.1 i
  · let g (i : Type) [Fintype i] : Bundle p i ≃o Bundle p i :=
      ((comparison p i).trans (frobMark other p i)).trans (comparison p i).symm
    have c {i : Type} [Fintype i] (x : Bundle p i) :
        comparison p i (g i x) = frobMark other p i (comparison p i x) := by
      simp only [g,OrderIso.trans_apply,OrderIso.apply_symm_apply]
    have iso (i : Type) [Fintype i] : Isometry (g i) := by
      apply Isometry.of_dist_eq
      intro x y
      rw [← metric p (g i x) (g i y),c,c,← metric p x y]
      exact (b.1 i).dist_eq _ _
    have law : Obeys p g := by
      intro i j _ _ t x
      apply (comparison p j).injective
      have ap {u v} [Fintype u] [Fintype v] (s : Matrix v u (AlgebraicClosureZMod p)) (Y : Bundle p u) :
          comparison p v (Y.map s) = (comparison p u Y).map s :=
        (AbsoluteShtuka.Realization.Carriers.forward p).app_map _ _
      rw [c,ap,ap,c]
      exact b.2.2.1 i j t _
    have red (i : Type) [Fintype i] (S : Ω.M.Sub i) :
        g i (Ω.red p S) = Ω.red p S := by
      apply (comparison p i).injective
      exact (c (Ω.red p S)).trans (b.2.1 i S)
    funext i _
    apply OrderIso.ext
    funext y
    obtain ⟨x,rfl⟩ := (comparison p i).surjective y
    rw [← c, uniquely_determined (p:=p) g iso law red i, left]

def sameData : Sync Ω larger where
  r := Pair.diagonal _
  l p := Pair.diagonal _
  s p := Pair.fromHom (AbsoluteShtuka.Realization.Carriers.send p) (lift_full p)
  cut _ _ := rfl
  move := by rintro _ _ _ _ _ rfl; rfl
  red := by rintro _ _ _ _ _ rfl; rfl
  resCut _ _ _ := rfl
  resMove := by rintro p g i _ x _ rfl;exact (AbsoluteShtuka.Realization.Carriers.on_move p g x).symm
  frob := by
    intro ha hb p i _ x y e
    change (AbsoluteShtuka.Realization.Carriers.send p).app i x = y at e
    subst y
    change (AbsoluteShtuka.Realization.Carriers.send p).app i (frobMark verified p i x) =
      frobMark other p i ((AbsoluteShtuka.Realization.Carriers.send p).app i x)
    rw [(canon p).1,(canon p).2]
    exact (left p x).symm
  sp := by rintro _ _ _ _ _ rfl; rfl
  base _ _ _ := rfl
  scale := by rintro _ _ _ _ _ _ _ _ rfl; rfl
  action := by rintro _ _ _ _ _ _ _ _ rfl; rfl
  glue := by intro p i _ x y a b e;exact LocalCore.unique_limit a b e
  weight := by
    intro p x y e
    change Ω.M.F at y
    have xy : x = y := by ext1;exact funext e
    subst y
    rfl

theorem enlarged : Calibrated larger :=
  ⟨other,sameData.sufficient ⟨Pair.diag _,fun _ => Pair.diag _,fun p =>
    (sameData.s p).sound (AbsoluteShtuka.Realization.Carriers.send p) (fun _ _ => Iff.rfl) (lift_full p)⟩⟩

theorem vector_gap :
    Calibrated Ω ∧ Calibrated larger ∧ (∃! f : Maps Ω larger, IsIso f) ∧
    ∀ p, ∀ f : (Ω.res p).M.W → (larger.res p).M.W, ¬ Function.Surjective f :=
  ⟨populated,enlarged,categorical populated enlarged,fun p => different p⟩
#print axioms lift_full
#print axioms canon
#print axioms enlarged
#print axioms vector_gap
end Carriers
end AbsoluteShtuka.Recognition
