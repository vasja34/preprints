module

public import UnaryHeights.Extensions.Side

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
theorem prices {U V : SubmoduleSystem.{0} ℤ} (f : Hom U V)
    (a : ∀ {i : Type} [Fintype i], U.Sub i → U.Sub i → ℝ≥0∞)
    (b : ∀ {i : Type} [Fintype i], V.Sub i → V.Sub i → ℝ≥0∞)
    (r : ∀ i [Fintype i] X Y, b (f.app i X) (f.app i Y) = a X Y) (q : Nat.Primes) :
    b ((⊥ : V.Sub Unit).comap (scalar q)) ⊥ = a ((⊥ : U.Sub Unit).comap (scalar q)) ⊥ ∧
    b (⊤ : V.Sub Unit) ((⊤ : V.Sub Unit).map (scalar q)) =
      a (⊤ : U.Sub Unit) ((⊤ : U.Sub Unit).map (scalar q)) := by
  constructor
  · simpa only [Hom.app_comap,map_bot] using r Unit ((⊥ : U.Sub Unit).comap (scalar q)) ⊥
  · simpa only [Hom.app_map,map_top] using r Unit ⊤ ((⊤ : U.Sub Unit).map (scalar q))

namespace Side
variable (M K : MeasuredSubmoduleSystem.{0} ℤ) (c : ℝ≥0)

theorem weights (q : Nat.Primes) :
    ker (sum M K c) q = ker M q + c * ker K q ∧
    defect (sum M K c) q = defect M q + c * defect K q := by
  change δ M K c ((⊥ : (P M K).Sub Unit).comap (scalar q)) (⊥ : (P M K).Sub Unit) = _ ∧
      δ M K c (⊤ : (P M K).Sub Unit) ((⊤ : (P M K).Sub Unit).map _) = _
  simp only [δ,Hom.app_comap,Hom.app_map,map_bot,map_top,ker,defect,and_self]

theorem extend : ∃ N : CompleteMeasuredSubmoduleSystem.{0} ℤ, Nonempty (InsertAt M N) ∧ ∀ q,
      ker N.toMeasuredSubmoduleSystem q = ker M q + c * ker K q ∧
      defect N.toMeasuredSubmoduleSystem q = defect M q + c * defect K q := by
  obtain ⟨N,u,h⟩ := (sum M K c).algebraic_independent_le_card
  change Hom (P M K) N.toSubmoduleSystem at u
  let f : InsertAt M N := {
    j X := u.app _ (put M K X)
    zero := fun i _ => by rw [zero,map_bot]
    add := fun X Y => by rw [plus,map_sup]
    image := fun t X => by rw [image,Hom.app_map]
    pull := fun t X Y => by rw [pull,map_inf,Hom.app_comap]
    rel := fun X Y => (h _ _ _).trans (keep M K c X Y) }
  refine ⟨N,⟨f⟩,fun q => ?_⟩
  have e := prices u (sum M K c).rel N.rel h q
  obtain ⟨s,t⟩ := weights M K c q
  exact ⟨e.1.trans s,e.2.trans t⟩
end Side

def other (p : Nat.Primes) : Nat.Primes :=
  if p.val = 2 then ⟨3,Nat.prime_three⟩ else ⟨2,Nat.prime_two⟩

theorem away (p : Nat.Primes) : p ≠ other p := by
  unfold other
  by_cases h : p.val = 2
  · erw [ite_eq_left h]
    intro e
    erw [e] at h
    exact (by decide : (3 : ℕ) ≠ 2) h
  · erw [ite_eq_right h]
    exact fun e => h (congrArg Subtype.val e)

structure Realization (T : ArithmeticProofFramework.ClosedSubmoduleSystem) (q : Nat.Primes) (c : ℝ≥0) where
  N : CompleteMeasuredSubmoduleSystem.{0} ℤ
  f : Frame T N
  k : ker N.toMeasuredSubmoduleSystem q = c
  d : defect N.toMeasuredSubmoduleSystem q = c

def realize (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (c : ℝ≥0) :
    Realization (place A p) (other p) c := by
  let q := other p
  let M := Bound.pre (place A p)
  let K := (residue A q).toMeasuredSubmoduleSystem
  have hu := Bound.unit_on_pre (T:=place A p) (A.subgroup_equiv_prod p) (away p)
  have hk : (⊤ : K.Sub Unit).map (scalar q) = ⊥ := (killed A q).1
  have a : ker M q = 0 := M.rel_eq_zero_of_le hu.1.le
  have b : defect M q = 0 := M.rel_eq_zero_of_le hu.2.ge
  have x : ker K q = 1 := by
    have t : (⊥ : K.Sub Unit).comap (scalar q) = ⊤ := top_unique (comap_submodule_iff.mp hk.le)
    rw [ker,t]
    exact (killed A q).2
  have y : defect K q = 1 := by
    rw [defect,hk]
    exact (killed A q).2
  let e := Side.extend M K c
  have z := e.choose_spec.2 q
  exact ⟨e.choose,Bound.frame (Classical.choice e.choose_spec.1),
    z.1.trans (by rw [a,x,mul_one,zero_add]),z.2.trans (by rw [b,y,mul_one,zero_add])⟩

end LocalExtensions
