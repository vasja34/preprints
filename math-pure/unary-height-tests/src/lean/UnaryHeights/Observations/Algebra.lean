module

public import UnaryHeights.Observations.Limits

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

namespace Both
variable {X X' : (place A p).Sub i} {Y Y' : (place B p).Sub i}
variable {U : (place A p).Sub k} {V : (place B p).Sub k}

theorem base (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (i : Type) [Fintype i] :
    Both A B p ((place A p).o.pow i) ((place B p).o.pow i) := words A B p (.base i)

theorem sup_lim {T : ClosedSubmoduleSystem} {s t : ℕ → T.Sub i} {P Q : T.Sub i}
    (h : Tendsto s atTop (𝓝 P)) (k : Tendsto t atTop (𝓝 Q)) :
    Tendsto (fun n => s n ⊔ t n) atTop (𝓝 (P ⊔ Q)) := by
  simpa only [Function.comp_def] using (EMetricSpaceEqOfEdistEqZeroTheory.continuous_gt_continuous.tendsto (P,Q)).comp (h.prodMk_nhds k)

theorem add (t : Matrix k i ℤ) (h : Both A B p X Y) (l : Both A B p U V) :
    Both A B p (X.map t ⊔ U) (Y.map t ⊔ V) := by
  obtain ⟨u,a,b⟩ := h.approx
  obtain ⟨v,c,d⟩ := l.approx
  refine of_words (fun n => .add t (u n) (v n)) ?_ ?_
  · exact sup_lim (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_matrix t a) c
  · exact sup_lim (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_matrix t b) d

theorem cut (t : Matrix k i ℤ) (h : Both A B p X Y) (l : Both A B p U V) :
    Both A B p (X ⊓ U.comap t) (Y ⊓ V.comap t) := by
  obtain ⟨u,a,b⟩ := h.approx
  obtain ⟨v,c,d⟩ := l.approx
  exact of_words (fun n => .cut t (u n) (v n)) (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_inst_complete_space_sub a (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_comap_submodule t c))
    (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_inst_complete_space_sub b (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_comap_submodule t d))

theorem sup (h : Both A B p X Y) (l : Both A B p X' Y') :
    Both A B p (X ⊔ X') (Y ⊔ Y') := by
  classical
  simpa only [matrix_eq_s] using add (1 : Matrix i i ℤ) h l

theorem transport {T : ClosedSubmoduleSystem} {Z : T.Sub i} {s : ℕ → T.Sub i} (f : T.Sub i → T.Sub i)
    (iso : ∀ {P Q : T.Sub i}, P ∈ T.C i → Q ∈ T.C i → T.rel (f P) (f Q) = T.rel P Q)
    (z : Z ∈ T.L i) (a : ∀ n, s n ∈ T.C i) (b : Tendsto s atTop (𝓝 Z)) :
    Tendsto (fun n => f (s n)) atTop (𝓝 (f Z)) := by
  apply EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr
  refine (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mp b).congr fun n => ?_
  exact (congrArg₂ (· + ·) (iso (a n) (T.L_le_C _ z)) (iso (T.L_le_C _ z) (a n))).symm

theorem move (h : Both A B p X Y) (r : ℚ) :
    Both A B p ((place A p).scale r X) ((place B p).scale r Y) := by
  obtain ⟨u,a,b⟩ := h.approx
  exact of_words (fun n => .move r (u n))
    (transport _ (rel_eq_enn_real _) h.lat (fun n => (u n).marked A p) a)
    (transport _ (rel_eq_enn_real _) h.flip.lat (fun n => (u n).marked B p) b)
end Both

end HeightTest
