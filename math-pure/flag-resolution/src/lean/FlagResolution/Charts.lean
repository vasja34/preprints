module

public import FlagResolution.Crossing

/-! # Solving each system by a coordinate isomorphism -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window.Cross
open Module

variable {K : Type} [Field K]

theorem chart {U : Type} [AddCommGroup U] [Module K U] (f : U → Four K)
    (g : Four K → U) {W : Submodule K (Four K)} {d : ℕ} (e : finrank K U = d)
    (a : ∀ u v, f (u+v) = f u + f v) (b : ∀ (c : K) v, f (c • v) = c • f v)
    (l : ∀ u, g (f u) = u) (r : ∀ v, v ∈ W ↔ f (g v) = v) :
    finrank K W = d := by
  let F : U →ₗ[K] Four K := ⟨⟨f,a⟩,b⟩
  have h : W = LinearMap.range F := by
    ext v
    rw [r]
    refine ⟨fun t => ⟨g v,t⟩,?_⟩
    rintro ⟨u,rfl⟩
    exact congrArg f (l u)
  have inj : Function.Injective F := Function.LeftInverse.injective (show Function.LeftInverse g f from l)
  rw [h,LinearMap.finrank_range_of_inj inj]
  exact e

theorem vanish {W : Submodule K (Four K)} (v : ∀ a b c d, (a,b,c,d) ∈ W →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) : finrank K W = 0 := by
  have e : W = ⊥ := by
    refine bot_unique fun u h => ?_
    obtain ⟨a,b,c,d⟩ := u
    obtain ⟨rfl,rfl,rfl,rfl⟩ := v a b c d h
    exact Submodule.zero_mem _
  rw [e]
  simp

theorem equations (a b c d : K) :
    x K (a,b,c,d) = a ∧ y K (a,b,c,d) = b ∧
      z K (a,b,c,d) = c ∧ t K (a,b,c,d) = d := ⟨rfl,rfl,rfl,rfl⟩

variable (K : Type) [Field K]

theorem size_a (j : Sign) :
    finrank K (A K j) = match j with | .low => 3 | .mid => 2 | .high => 1 := by
  cases j
  case' low => apply chart (fun u : K × K × K => (0,u.1,u.2.1,u.2.2)) (fun v => v.2)
  case' mid => apply chart (fun u : K × K => (0,u.1,u.1,u.2)) (fun v => (v.2.1,v.2.2.2))
  case' high => apply chart (fun u : K => (0,u,u,0)) (fun v => v.2.1)
  all_goals first
    | simp [Module.finrank_prod]; done
    | intros; simp; done
    | rintro ⟨a,b,c,d⟩; simp [A,LinearMap.mem_ker,equations,sub_eq_zero]; grind

end FlagResolution.Window.Cross
