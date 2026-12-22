module

public import UnaryHeights.Extensions.Dichotomy

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000

open MinimalSystems RankComparison

theorem explicit :
    Result Ω ∧ Result (alternate Ω) ∧ (∃! z, Global Ω (alternate Ω) z) ∧
    (¬ ∃ u, Embeds Ω (alternate Ω) u) ∧ (¬ ∃ u, Embeds (alternate Ω) Ω u) :=
  ⟨absolute,partners Ω realized⟩

theorem fork :
    Result (family 0) ∧ Result (family 1) ∧
    (∀ p, IsEmpty (MapAt (family 0) (family 1) p) ∧
      ∀ f : MapAt (family 1) (family 0) p, ¬ Function.Injective (f.app Unit)) ∧
    (∀ p q, RankComparison.read (family 0) p q = RankComparison.read (family 1) p q) :=
  ⟨arithmetic _,arithmetic _,fun p => ⟨obstruction p,collapse p⟩,
    fun p q => (same_read Ω (foreignPart Ω 0) p q).symm.trans (same_read Ω (foreignPart Ω 1) p q)⟩

def Arrow (A B : ArithmeticGaussianGeometry) := ∃ u, Embeds A B u
def Class (A : ArithmeticGaussianGeometry) := Result A ∧ Free.Local A

theorem incompatible (A : ArithmeticGaussianGeometry) :
    ¬ (Arrow A (Free.variant 0) ∧ Arrow A (Free.variant 1)) ∧
    ¬ (Arrow (Free.variant 0) A ∧ Arrow (Free.variant 1) A) := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  let d := fun B : ArithmeticGaussianGeometry => defect (place B p).toMeasuredSubmoduleSystem p
  have h {B C : ArithmeticGaussianGeometry} : Arrow B C → d B = d C := by
    rintro ⟨u,g⟩
    exact (prices (u.2 p) (place B p).rel (place C p).rel (g.2 p).2.1 p).2.symm
  have diff : d (Free.variant 0) ≠ d (Free.variant 1) := by
    intro e
    have t := ((Free.scalar_law 0 p p).2.1.symm.trans e).trans (Free.scalar_law 1 p p).2.1
    have bad := (ENNReal.add_right_inj ENNReal.one_ne_top).mp t
    exact zero_ne_one (ENNReal.coe_injective bad : (0 : ℝ≥0) = 1)
  exact ⟨fun ⟨a,b⟩ => diff ((h a).symm.trans (h b)),fun ⟨a,b⟩ => diff ((h a).trans (h b).symm)⟩

theorem no_universal :
    (¬ ∃ A : ArithmeticGaussianGeometry, ∀ B, Class B → Arrow A B) ∧
    (¬ ∃ A : ArithmeticGaussianGeometry, ∀ B, Class B → Arrow B A) := by
  have c (w : Weights) : Class (Free.variant w) := ⟨Free.arithmetic w,Free.regular w⟩
  exact ⟨fun ⟨A,h⟩ => (incompatible A).1 ⟨h _ (c 0),h _ (c 1)⟩,
    fun ⟨A,h⟩ => (incompatible A).2 ⟨h _ (c 0),h _ (c 1)⟩⟩

theorem internal (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    Nontrivial (Inside.U (place A p)) ∧
    (∃! _m : Module ℚ (Inside.U (place A p)), True) ∧
    ∀ i [Fintype i] (S Y : (place A p).Sub i), S ∈ (place A p).C i →
      (Inside.sectionOf (place A p) S ⊆ Inside.sectionOf (place A p) Y ↔ S ≤ Y) :=
  ⟨Inside.inhabited A p,Inside.unique (T:=place A p) (p:=p) (A.subgroup_equiv_prod p),
   fun _ _ _ _ s => Inside.faithful _ s⟩

end LocalExtensions
