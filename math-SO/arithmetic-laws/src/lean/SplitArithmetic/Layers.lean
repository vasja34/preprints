import SplitArithmetic.Discovery
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Intrinsic rational filtration. We will lift the entire stabilizer
without choosing a Jordan normal form. -/
namespace SplitArithmetic.Flag
open Module
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {B : End ℚ V} {q : V →ₗ[ℚ] W}

structure QuotientData (B : End ℚ V) (q : V →ₗ[ℚ] W) : Prop where
  onto : Function.Surjective q
  exactness : q.ker = B.range

def layer (B : End ℚ V) (q : V →ₗ[ℚ] W) (s : ℕ) := (B^s).ker.map q

def respects (B : End ℚ V) (q : V →ₗ[ℚ] W) (T : End ℚ W) :=
  ∀ s x, x ∈ layer B q s → T x ∈ layer B q s

theorem killed (u : QuotientData B q) (x : V) : q (B x) = 0 := by
  rw [← LinearMap.mem_ker,u.exactness]
  exact LinearMap.mem_range_self _ _

theorem zero (B : End ℚ V) (q : V →ₗ[ℚ] W) : layer B q 0 = ⊥ := by
  have e : B^0 = LinearMap.id := by rw [pow_zero];rfl
  rw [layer,e,LinearMap.ker_id,Submodule.map_bot]

theorem grows (B : End ℚ V) (q : V →ₗ[ℚ] W) : Monotone (layer B q) := by
  apply monotone_nat_of_le_succ
  intro n
  apply Submodule.map_mono
  rw [pow_succ']
  exact LinearMap.ker_le_ker_comp _ _

theorem induced {F : End ℚ V} (e : Commute F B) {T : End ℚ W}
    (a : ∀ x, q (F x) = T (q x)) : respects B q T := by
  rintro s _ ⟨x,t,rfl⟩
  refine ⟨F x,?_,a _⟩
  change (B^s) x = 0 at t
  change (B^s*F) x = 0
  rw [← (e.pow_right s).eq,mul_apply_eq_comp,t,map_zero]

variable [FiniteDimensional ℚ V]

theorem fills (u : QuotientData B q) :
    layer B q (finrank ℚ V) = ⊤ := by
  let n := finrank ℚ V
  have k : (B^(n+1)).ker = (B^n).ker :=
    Module.End.ker_pow_eq_ker_pow_finrank_of_le (Nat.le_succ _)
  have l : (B^(n+1)).range = (B^n).range := by
    have x := (B^(n+1)).finrank_range_add_finrank_ker
    rw [k] at x
    have y := (B^n).finrank_range_add_finrank_ker
    apply Submodule.eq_of_le_of_finrank_eq _ (show finrank ℚ (B^(n+1)).range =
      finrank ℚ (B^n).range by omega)
    rw [pow_succ]
    rintro _ ⟨t,rfl⟩
    exact ⟨B t,rfl⟩
  apply eq_top_iff.mpr
  intro w _
  obtain ⟨x,rfl⟩ := u.onto w
  have a : (B^n) x ∈ (B^(n+1)).range := by rw [l];exact LinearMap.mem_range_self _ _
  obtain ⟨v,g⟩ := a
  refine ⟨x-B v,?_,by rw [map_sub,killed u,sub_zero]⟩
  change (B^n) (x-B v) = 0
  rw [map_sub,sub_eq_zero]
  rw [pow_succ, mul_apply_eq_comp] at g
  exact g.symm

end SplitArithmetic.Flag
