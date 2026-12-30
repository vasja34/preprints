import SplitArithmetic.Bottom

/-! An integral multiple of a rank-one map gives a strict unit and its
strict inverse. Conjugation fails even to commute with the old direction. -/
namespace SplitArithmetic.Flag
open Module
variable {W : Type} [AddCommGroup W] [Module ℚ W] {T : End ℚ W}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {P : ArrayZ ι}
  {q : Space ι →ₗ[ℚ] W}

theorem unit_pair (s : Sheet P) (c : QuotientData (rationalB P) q)
    {N : End ℚ W} (g : literal P q N) (w : ∀ x, N (N x) = 0) :
    literal P q (1+N) ∧ literal P q (1-N) ∧
    (1+N)*(1-N) = 1 ∧ (1-N)*(1+N) = 1 := by
  obtain ⟨M,e,a⟩ := rational_action g
  have z : N*N=0 := LinearMap.ext w
  refine ⟨?_,?_,?_,?_⟩
  · apply signed_action (M:=1+M) s c
    · rw [add_mul,mul_add,e,mul_one,one_mul]
    intro x
    rw [rational_add,rational_one,LinearMap.add_apply,map_add,a];rfl
  · apply signed_action (M:=1+ -M) s c
    · rw [add_mul,mul_add,neg_mul,mul_neg,e,mul_one,one_mul]
    intro x
    rw [rational_add,rational_one,rational_neg,LinearMap.add_apply,LinearMap.neg_apply,
      map_add,map_neg,a,sub_eq_add_neg];rfl
  · rw [add_mul,one_mul,mul_sub,mul_one,z];abel
  rw [sub_mul,one_mul,mul_add,mul_one,z];abel

theorem moves {f : W →ₗ[ℚ] ℚ} {v : W} (a : f v = 0) (b : f (T v) = 1)
    {k : ℚ} (p : 0 < k) {d : ℚ} (t : negative d T) :
    let N := k • f.smulRight v
    ¬Commute T ((1+N)*T*(1-N)) := by
  intro N e
  have y := congrArg f (LinearMap.congr_fun e.eq v)
  dsimp only [mul_apply_eq_comp, LinearMap.add_apply,LinearMap.sub_apply, N,
    LinearMap.smul_apply,LinearMap.smulRight_apply] at y
  simp [a,b,map_sub,map_add,t v] at y
  linarith

theorem noninvariant [Nontrivial W] (s : Sheet P) (c : QuotientData (rationalB P) q)
    {d : ℚ} (p : 0 < d) (t : negative d T) :
    ∃ U V : End ℚ W, literal P q U ∧ literal P q V ∧ U*V=1 ∧ V*U=1 ∧
      ¬Commute T (U*T*V) ∧ ∀ a b : ℚ, U*T*V ≠ a • (1:End ℚ W) + b • T := by
  obtain ⟨v,n,z⟩ := first c
  obtain ⟨f,a,b⟩ := pair n p t
  obtain ⟨k,y,g⟩ := (rational_test s c).mp (z f)
  have e (x : W) : ((k:ℚ) • f.smulRight v) (((k:ℚ) • f.smulRight v) x) = 0 := by
    simp [a]
  obtain ⟨u,w,i,j⟩ := unit_pair s c g e
  have h := moves a b (by positivity : 0 < (k:ℚ)) t
  refine ⟨_,_,u,w,i,j,h,fun r l v => h ?_⟩
  rw [v]
  exact ((Commute.one_right T).smul_right r).add_right ((Commute.refl T).smul_right l)

end SplitArithmetic.Flag
