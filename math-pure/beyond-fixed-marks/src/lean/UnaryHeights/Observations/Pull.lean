module

public import UnaryHeights.Observations.Operations

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

theorem decreasing {T : ClosedSubmoduleSystem} {S : ℝ → T.Sub i} {L : T.Sub i}
    (d : ∀ r, L ≤ S r) (φ : ℝ)
    (c : Tendsto (fun r => T.rel (S r) (T.subInProof φ L)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => T.subInProof φ (S n)) atTop (𝓝 (T.subInProof φ L)) := by
  apply EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (c.comp tendsto_natCast_atTop_atTop) (fun _ => zero_le) fun n => ?_
  have h := T.rel_le_enn_real (S n) (T.subInProof φ L) (T.scale φ (T.o.pow i))
  rw [show T.subInProof φ L ⊔ T.scale φ (T.o.pow i) = T.subInProof φ L from
    sup_eq_left.mpr le_sup_right] at h
  rw [T.rel_eq_zero_of_le (show T.subInProof φ L ≤ T.subInProof φ (S n) from sup_le_sup (d n) le_rfl),add_zero]
  exact h

theorem nested_cut {T : ClosedSubmoduleSystem} {Z : T.Sub i} {W : T.Sub k}
    (t : Matrix k i ℤ) (z : Z ∈ T.C i) (w : W ∈ T.C k) (φ : ℝ) :
    Tendsto (fun n : ℕ => T.subInProof φ (T.subInProof n Z ⊓ (T.subInProof n W).comap t))
      atTop (𝓝 (T.subInProof φ (Z ⊓ W.comap t))) := by
  let S := fun r : ℝ => T.subInProof r Z ⊓ (T.subInProof r W).comap t
  have m : ∀ r, S r ∈ T.C i := fun r => T.inf_comap_mem_C t _ (sub_le_sup_left_mem r z) _ (sub_le_sup_left_mem r w)
  have a : Antitone S := fun _ _ h => inf_le_inf (shift_monotone_le h Z) (monotone_setoid t (shift_monotone_le h W))
  obtain ⟨d,c⟩ := range_gt_rel m a
  have l (r) : T.subClosedSubmoduleSystem (Set.range S) ≤ S r := d.2.1 _ ⟨r,rfl⟩
  have b (r) : Z ⊓ W.comap t ≤ S r := inf_le_inf le_sup_left (monotone_setoid t le_sup_left)
  have eq : T.subClosedSubmoduleSystem (Set.range S) = Z ⊓ W.comap t := by
    refine le_antisymm (le_inf ?_ ?_) (d.2.2 _ (T.inf_comap_mem_C t _ z _ w) ?_)
    · exact s_bound d.1 z fun n => (l n).trans inf_le_left
    · exact comap_submodule_iff.mp (s_bound (T.map_mem_C t _ d.1) w fun n =>
        comap_submodule_iff.mpr ((l n).trans inf_le_right))
    · rintro _ ⟨r,rfl⟩
      exact b r
  rw [eq] at c
  exact decreasing b φ (c φ)

namespace MatchAt
variable {X X' : (place A p).Sub i} {Y Y' : (place B p).Sub i}
variable {U : (place A p).Sub k} {V : (place B p).Sub k}

theorem pull (t : Matrix k i ℤ) (h : MatchAt A B p X Y) (l : MatchAt A B p U V) :
    MatchAt A B p (X ⊓ U.comap t) (Y ⊓ V.comap t) :=
  ⟨(place A p).inf_comap_mem_C t X h.left U l.left,(place B p).inf_comap_mem_C t Y h.right V l.right,fun j =>
    Both.lim (fun n => (Both.cut t (h.tubes n) (l.tubes n)).tube j)
      (nested_cut t h.left l.left j) (nested_cut t h.right l.right j)⟩

theorem meet (h : MatchAt A B p X Y) (l : MatchAt A B p X' Y') :
    MatchAt A B p (X ⊓ X') (Y ⊓ Y') := by
  classical
  simpa only [comap_one] using pull 1 h l

theorem split [DecidableEq k] (t : Matrix k i ℤ) (s : Matrix i k ℤ) (e : t * s = 1)
    (h : MatchAt A B p X Y) : MatchAt A B p (X.comap s) (Y.comap s) := by
  simpa only [LocalExtensions.Frame.restrict_eq t s e] using pull s (h.map t) h
end MatchAt

end HeightTest
