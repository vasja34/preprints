import SplitArithmetic.Telescope

/-! At stage s+1 the residual kills layer s. Factor it through
the s-th power of B, and lift it inside the kernel of the next power. -/
namespace SplitArithmetic.Flag
open Module
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {B : End ℚ V} {q : V →ₗ[ℚ] W} {T : End ℚ W}

theorem patch (u : QuotientData B q) (s : ℕ) (g : respects B q T) (L : End ℚ V)
    (e : Commute L B) (a : ∀ x, q x ∈ layer B q s → q (L x) = T (q x)) :
    ∃ F : End ℚ V, B^(s+1)*F = 0 ∧ F*B^(s+1) = 0 ∧
      ∀ x, q x ∈ layer B q (s+1) → q (F ((B^s) x)) = T (q x)-q (L x) := by
  have k : q.ker ≤ (q ∘ₗ L).ker := by
    rw [u.exactness]
    rintro _ ⟨x,rfl⟩
    change q ((L*B) x) = 0
    rw [e.eq,mul_apply_eq_comp,killed u]
  obtain ⟨S,l⟩ := factor q _ k
  have z := induced (q:=q) e (T:=S) (fun x => (l x).symm)
  let D := T-S
  let A := layer B q (s+1)
  let d : A →ₗ[ℚ] A := (D ∘ₗ A.subtype).codRestrict _ fun x =>
    A.sub_mem (g _ _ x.property) (z _ _ x.property)
  obtain ⟨R,r⟩ := d.exists_extend
  have y (x : V) (h : q x ∈ A) : (R (q x)).val = T (q x)-q (L x) := by
    change ((R ∘ₗ A.subtype) ⟨q x,h⟩).val = _
    rw [r]
    change T (q x)-S (q x) = _
    rw [l];rfl
  have i : (B^s).ker ≤ (R ∘ₗ q).ker := by
    intro x h
    have j : q x ∈ layer B q s := ⟨x,h,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact (y _ (grows B q (Nat.le_succ s) j)).trans (sub_eq_zero.mpr (a _ j).symm)
  obtain ⟨C,w⟩ := factor (B^s) _ i
  obtain ⟨E,f⟩ := section_at B q (s+1)
  let F : End ℚ V := (B^(s+1)).ker.subtype ∘ₗ E ∘ₗ C
  refine ⟨F,?_,?_,?_⟩
  · exact LinearMap.ext fun x => (E (C x)).property
  · apply LinearMap.ext
    intro x
    rw [pow_succ,mul_apply_eq_comp,mul_apply_eq_comp]
    change (E (C ((B^s) (B x)))).val = 0
    rw [w,LinearMap.comp_apply,killed u,map_zero,map_zero]
    rfl
  intro x h
  exact (f _).trans ((congrArg Subtype.val (w x)).trans (y _ h))

theorem partial_lift (u : QuotientData B q) (g : respects B q T) (s : ℕ) :
    ∃ L : End ℚ V, Commute L B ∧ ∀ x, q x ∈ layer B q s → q (L x) = T (q x) := by
  induction s with
  | zero =>
    refine ⟨0,Commute.zero_left _,fun x h => ?_⟩
    rw [zero,Submodule.mem_bot] at h
    simp [h]
  | succ s ih =>
    obtain ⟨L,e,a⟩ := ih
    obtain ⟨F,y,z,t⟩ := patch u s g L e a
    have w : Commute (ladder B F s) B := by
      have h := telescope B F s
      rw [y,z,add_zero,zero_add] at h
      exact h
    refine ⟨L+ladder B F s,e.add_left w,fun x h => ?_⟩
    rw [LinearMap.add_apply,map_add,ladder_action u,t x h]
    abel

theorem lifting [FiniteDimensional ℚ V] (u : QuotientData B q) :
    respects B q T ↔ ∃ F : End ℚ V, Commute F B ∧ ∀ x, q (F x) = T (q x) := by
  constructor
  · intro g
    obtain ⟨F,e,a⟩ := partial_lift u g (finrank ℚ V)
    exact ⟨F,e,fun x => a x (by rw [fills u];exact Submodule.mem_top)⟩
  rintro ⟨F,e,a⟩
  exact induced e a

end SplitArithmetic.Flag
