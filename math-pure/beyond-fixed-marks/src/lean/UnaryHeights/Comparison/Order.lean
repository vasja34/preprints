module

public import UnaryHeights.Comparison.Rational

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice ArithmeticProofFramework.CompleteRankLattice Filter Topology
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
variable {L N : Type*} [CompleteRankLattice L] [CompleteRankLattice N] {Q : Type*}

-- Every element is an infimum of countable joins of prescribed dense elements.
theorem sandwich {q : Q → L} (d : DenseRange q) (x z : L)
    (h : ∀ u : ℕ → Q, x ≤ ⨆ n, q (u n) → z ≤ ⨆ n, q (u n)) : z ≤ x := by
  apply a_le_b
  by_contra! pos
  let r := rel z x
  let a (n : ℕ) := (1/2 : ℝ)^n * (r / 4)
  have ap (n : ℕ) : 0 < a n := by unfold a r; positivity
  have hs : HasSum a (r/2) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_right (r/4) using 1
    ring
  choose u hu using fun n => d.exists_dist_lt x (ap n)
  have small (n) : rel x (q (u n)) + rel (q (u n)) x < a n := by
    rw [← rank_distance_eq_rel_add_rel]
    exact hu n
  let y (n : ℕ) := q (u n)
  have cover : x ≤ ⨆ n, y n := by
    apply a_le_b
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hs.summable.tendsto_atTop_zero
      (fun n => (rel_bound x (le_iSup y n)).trans
        ((le_add_of_nonneg_right (rel_nonneg _ _)).trans (small n).le))
  have f (s : Finset ℕ) : rel (s.sup y) x ≤ ∑ n ∈ s, a n := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty,rel_eq_zero bot_le,Finset.sum_empty]
    | @insert n s hn ih =>
      rw [Finset.sup_insert,Finset.sum_insert hn]
      exact (rel_bound_directed_partial_sups _ _ _).trans (add_le_add
        ((le_add_of_nonneg_left (rel_nonneg _ _)).trans (small n).le) ih)
  obtain ⟨s,k⟩ := sup_strict_bound y (show 0 < r/2 by unfold r; positivity)
  have b := (f s).trans ((hs.summable.sum_le_tsum s fun n _ => (ap n).le).trans hs.tsum_eq.le)
  have incl : s.sup y ≤ ⨆ n, y n := Finset.sup_le fun n _ => le_iSup y n
  have b' := (rel_bound_enn_real (h u cover) x).trans (rel_bound_trans (⨆ n, y n) (s.sup y) x)
  change rel z x ≤ rel (⨆ n, y n) (s.sup y) + _ at b'
  rw [show rel (⨆ n, y n) (s.sup y) = val (⨆ n, y n) - val (s.sup y) by rw [rel,inf_eq_right.mpr incl]] at b'
  change r ≤ _ at b'
  linarith

theorem order_ext {q : Q → L} (d : DenseRange q) {f g : L ≃o N} (h : ∀ e, f (q e) = g (q e)) :
    f = g := by
  have le (a b : L ≃o N) (eq : ∀ e, a (q e) = b (q e)) (x : L) : a x ≤ b x := by
    rw [← b.symm_apply_le]
    refine sandwich d _ _ ?_
    intro u hu
    rw [b.symm_apply_le,OrderIso.map_iSup]
    have ha := a.monotone hu
    rw [OrderIso.map_iSup] at ha
    simpa only [eq] using ha
  exact OrderIso.ext <| funext fun x => le_antisymm (le f g h x) (le g f (fun e => (h e).symm) x)

open SubmoduleSystem FiniteMassSubmoduleSystem
variable {A B : ArithmeticGaussianGeometry}
def Geometric (A B : ArithmeticGaussianGeometry) (f : Arrow A B) : Prop :=
  Marked A B f ∧ ∀ i [Fintype i], ∃ φ : A.M.Sub i ≃o B.M.Sub i, ∀ x, φ x = f.app i x

theorem geometric (h : Profiles A B) : Geometric A B (arrow h) :=
  ⟨marked h,fun i _ => ⟨equiv h i,fun _ => rfl⟩⟩

theorem determined {f g : Arrow A B} (a : Geometric A B f) (b : Geometric A B g) : f = g := by
  refine Hom.ext fun i _ x => ?_
  obtain ⟨r,hr⟩ := a.2 i
  obtain ⟨s,hs⟩ := b.2 i
  have e : r = s := order_ext (dense A i) fun t => by rw [hr,hs,on_terms a.1,on_terms b.1]
  rw [← hr,← hs,e]

theorem natural {f : Arrow A B} (a : Geometric A B f) : Refines A B := by
  intro u hu
  obtain ⟨r,hr⟩ := a.2 Unit
  have t : ∀ e : Form Unit, r (ev A e) = ev B e := fun e => (hr _).trans (on_terms a.1 e)
  unfold Covers at *
  have tr := congrArg r hu
  simpa only [OrderIso.map_iSup,OrderIso.map_top,t] using tr

theorem classification : Refines A B ↔ ∃! f : Arrow A B, Geometric A B f := by
  constructor
  · intro h
    exact ⟨_,geometric (profile h),fun _ hg => determined hg (geometric (profile h))⟩
  · rintro ⟨_,ha,-⟩
    exact natural ha

theorem automatic {f : Arrow A B} (a : Geometric A B f) :
    SubAppCondition (M := A.M) (N := B.M) f ∧
    ∀ g i [Fintype i] (x : A.M.Sub i), f.app i ((A.act.hom g).app i x) =
      (B.act.hom g).app i (f.app i x) := by
  let h : Profiles A B := profile (natural a)
  rw [determined a (geometric h)]
  exact ⟨numerical h,fun g _ _ x => act h g x⟩

end RankComparison
