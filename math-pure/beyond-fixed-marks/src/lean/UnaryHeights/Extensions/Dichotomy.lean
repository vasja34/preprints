module

public import UnaryHeights.Extensions.Rigidity

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
open MinimalSystems RankComparison
variable (A : ArithmeticGaussianGeometry) (w : Atlas A)

theorem same_read (p : Nat.Primes) (q : Probe) :
    RankComparison.read A p q = RankComparison.read (Modify.reduced A w) p q := by
  unfold RankComparison.read
  rw [← IntegralRealization.forced,← IntegralRealization.forced]
  rfl

theorem core_comparison (m : Minimal A) (p : Nat.Primes) :
    ∃ b : LocalFrame A (Modify.reduced A w) p, Preserves A (Modify.reduced A w) p b ∧
      (∀ i [Fintype i] (S : A.M.Sub i), b.j (A.realize p S) = (Modify.reduced A w).realize p S) ∧
      (∀ i [Fintype i] Y, (Y ∈ (place (Modify.reduced A w) p).C i ↔
        ∃ X ∈ (place A p).C i, b.j X = Y) ∧
        (Y ∈ (place (Modify.reduced A w) p).L i ↔ ∃ X ∈ (place A p).L i, b.j X = Y)) ∧
      ∀ d, Preserves A (Modify.reduced A w) p d →
        (∀ i [Fintype i] (S : A.M.Sub i), d.j (A.realize p S) = (Modify.reduced A w).realize p S) →
        ∀ i [Fintype i] (X : (place A p).Sub i), X ∈ (place A p).C i → b.j X = d.j X := by
  have h := Preserves.spec A w p m
  refine ⟨_,h,fun _ _ => Modify.marked A w p m,
    fun _ _ Y => ⟨Modify.exact_c A w p m Y,Modify.exact_l A w p m Y⟩,?_⟩
  intro d g e _ _ _ x
  exact h.unique g m (fun i _ S => (Modify.marked A w p m S).trans (e i S).symm) x

def flip (p : Nat.Primes) : ℝ≥0 := if κ A p = 0 then 1 else 0
abbrev alternate := Modify.reduced A (foreignPart A (flip A))

theorem opposite (p : Nat.Primes) :
    κ (alternate A) p ≠ κ A p ∧
    (IsEmpty (MapAt A (alternate A) p) ∨ IsEmpty (MapAt (alternate A) A p)) := by
  have e : κ (alternate A) p = (flip A p : ℝ≥0∞) :=
    (Modify.reads A (foreignPart A (flip A)) p (other p)).1.trans (realize A p (flip A p)).k
  by_cases h : κ A p = 0
  · have g : κ (alternate A) p = 1 := by simpa only [flip,h,ite_true,ENNReal.coe_one] using e
    exact ⟨by rw [g,h]; exact one_ne_zero,Or.inl ⟨fun f =>
      zero_ne_one ((bare f h).symm.trans g)⟩⟩
  · have g : κ (alternate A) p = 0 := by simpa only [flip,ite_eq_right h,ENNReal.coe_zero] using e
    exact ⟨by rw [g]; exact Ne.symm h,Or.inr ⟨fun f => h (bare f g)⟩⟩

theorem apart (p : Nat.Primes) :
    (∀ f, ¬ Test A (alternate A) p f) ∧ (∀ f, ¬ Test (alternate A) A p f) :=
  ⟨fun f h => (opposite A p).1 (invariant f h.index).1,
   fun f h => (opposite A p).1 (invariant f h.index).1.symm⟩

theorem partners (m : Minimal A) :
    Result (alternate A) ∧ (∃! z, Global A (alternate A) z) ∧
    (¬ ∃ u, Embeds A (alternate A) u) ∧ (¬ ∃ u, Embeds (alternate A) A u) := by
  have b : Minimal (alternate A) := Modify.minimal _ _ m.1
  have s : Spectrum A (alternate A) := by
    intro p q r
    rw [same_read A (foreignPart A (flip A)) p q,same_read A (foreignPart A (flip A)) p r]
    exact id
  let l : Nat.Primes := ⟨2,Nat.prime_two⟩
  exact ⟨MinimalSystems.complete b,(global_iff m.1.2.1 b.1.2.1).mp s,
    fun ⟨_,h⟩ => (opposite A l).1 (congrFun (necessary h).1.symm l),
    fun ⟨_,h⟩ => (opposite A l).1 (congrFun (necessary h).1 l)⟩

end LocalExtensions
