import SplitArithmetic.RationalTest

/-! All rank-one maps into the first nonzero layer preserve the flag. -/
namespace SplitArithmetic.Flag
open Module
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {B : End ℚ V} {q : V →ₗ[ℚ] W}

theorem first [FiniteDimensional ℚ V] [Nontrivial W] (u : QuotientData B q) :
    ∃ v : W, v ≠ 0 ∧ ∀ f : W →ₗ[ℚ] ℚ, respects B q (f.smulRight v) := by
  classical
  have e : ∃ n, layer B q n ≠ ⊥ := ⟨_,by rw [fills u];exact top_ne_bot⟩
  obtain ⟨v,h,n⟩ := (Submodule.ne_bot_iff _).mp (Nat.find_spec e)
  refine ⟨v,n,fun f i x a => ?_⟩
  by_cases b : layer B q i = ⊥
  · rw [b,Submodule.mem_bot] at a
    rw [a,map_zero]
    exact Submodule.zero_mem _
  exact (layer B q i).smul_mem (f x) (grows B q (Nat.find_min' e b) h)

theorem separate {v : W} (g : v ≠ 0) : ∃ f : W →ₗ[ℚ] ℚ, f v = 1 := by
  obtain ⟨f,_,e⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule ℚ W) →ₗ[ℚ] ℚ) (show v ∉ (⊥:Submodule ℚ W) from g) (1:ℚ)
  exact ⟨f,e⟩

theorem pair {v : W} (g : v ≠ 0) {d : ℚ} (p : 0 < d) {T : End ℚ W} (e : negative d T) :
    ∃ f : W →ₗ[ℚ] ℚ, f v = 0 ∧ f (T v) = 1 := by
  let A := Submodule.span ℚ ({v} : Set W)
  have a : T v ∉ A := by
    intro h
    obtain ⟨r,t⟩ := Submodule.mem_span_singleton.mp h
    have y := e v
    rw [← t,map_smul,← t,smul_smul] at y
    have b := smul_left_injective ℚ g y
    linarith [mul_self_nonneg r]
  obtain ⟨f,l,u⟩ := LinearMap.exists_extend_of_notMem (0 : A →ₗ[ℚ] ℚ) a (1:ℚ)
  have h : v ∈ A := Submodule.subset_span (Set.mem_singleton v)
  exact ⟨f,LinearMap.congr_fun l ⟨v,h⟩,u⟩

theorem scalar_only [FiniteDimensional ℚ V] [Nontrivial W] (u : QuotientData B q)
    {T : End ℚ W} (g : ∀ U, respects B q U → Commute T U) : ∃ a : ℚ, T = a • (1:End ℚ W) := by
  obtain ⟨v,n,b⟩ := first u
  obtain ⟨l,t⟩ := separate n
  have h (f : W →ₗ[ℚ] ℚ) (x : W) : f x • T v = f (T x) • v := by
    rw [← map_smul]
    exact LinearMap.congr_fun (g _ (b f)).eq x
  have e := h l v
  rw [t,one_smul] at e
  refine ⟨l (T v),LinearMap.ext fun x => ?_⟩
  change T x = l (T v) • x
  by_contra r
  obtain ⟨f,s⟩ := separate (sub_ne_zero.mpr r)
  have j := h f x
  rw [e,smul_smul] at j
  have w := smul_left_injective ℚ n j
  rw [map_sub,map_smul,smul_eq_mul,mul_comm, w] at s
  linarith

end SplitArithmetic.Flag
