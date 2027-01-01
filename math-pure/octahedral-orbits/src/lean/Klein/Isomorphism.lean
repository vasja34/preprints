import Klein.Factor

/-! No tuple test occurs in the parameters or their identification rule. -/
namespace Klein
open MulAction
universe u v s t
variable {G : Type u} {X : Type v} {K : Type s} {Y : Type t}
  [Group G] [MulAction G X] [Group K] [MulAction K Y]

def ActionIso (G : Type u) (X : Type v) (K : Type s) (Y : Type t)
    [Group G] [MulAction G X] [Group K] [MulAction K Y] : Prop :=
  ∃ φ : G ≃* K, ∃ e : X ≃ Y, ∀ (g : G) (x : X), e (g • x) = φ g • e x

/-- Inner automorphisms are already among the allowed group isomorphisms. -/
def PairIso (H : Subgroup G) (J : Subgroup K) : Prop :=
  ∃ φ : G ≃* K, ∀ g, g ∈ H ↔ φ g ∈ J

theorem ActionIso.symm (h : ActionIso G X K Y) : ActionIso K Y G X := by
  obtain ⟨φ,e,he⟩ := h
  refine ⟨φ.symm,e.symm,fun k y => e.injective ?_⟩
  rw [Equiv.apply_symm_apply,he,Equiv.apply_symm_apply,MulEquiv.apply_symm_apply]

theorem ActionIso.rc (h : ActionIso G X K Y) (d : ℕ) (suff : RCLe G X d) : RCLe K Y d := by
  obtain ⟨φ,e,he⟩ := h
  intro n hn u v loc
  have trans (s : Finset (Fin n)) (hs : s.card = d) :
      ∃ g : G, ∀ i ∈ s, g • e.symm (u i) = e.symm (v i) := by
    obtain ⟨k, hk⟩ := loc s hs
    refine ⟨φ.symm k,fun i hi => e.injective ?_⟩
    rw [he,Equiv.apply_symm_apply,MulEquiv.apply_symm_apply,Equiv.apply_symm_apply,hk i hi]
  obtain ⟨g,hg⟩ := suff n hn (fun i => e.symm (u i)) (fun i => e.symm (v i)) trans
  refine ⟨φ g,fun i => ?_⟩
  have eq := congrArg e (hg i)
  rwa [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at eq

theorem ActionIso.exact (h : ActionIso G X K Y) : ExactThree G X ↔ ExactThree K Y :=
  and_congr ⟨h.rc 3,h.symm.rc 3⟩ (not_congr ⟨h.rc 2,h.symm.rc 2⟩)

theorem ActionIso.faithful (h : ActionIso G X K Y) [FaithfulSMul G X] :
    FaithfulSMul K Y := by
  obtain ⟨φ,e,he⟩ := h
  constructor
  intro a b h
  apply φ.symm.injective
  apply eq_of_smul_eq_smul (α := X)
  intro x
  apply e.injective
  rw [he,he,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply,h]

theorem ActionIso.primitive (h : ActionIso G X K Y) [IsPreprimitive G X] :
    IsPreprimitive K Y := by
  obtain ⟨φ,e,he⟩ := h
  let f : X →ₑ[φ] Y := ⟨e,he⟩
  exact IsPreprimitive.of_surjective (f:=f) e.surjective

theorem ActionIso.pair [IsPretransitive K Y] (h : ActionIso G X K Y) (p : X) (q : Y) :
    PairIso (stabilizer G p) (stabilizer K q) := by
  obtain ⟨φ,e,he⟩ := h
  obtain ⟨t,ht⟩ := exists_smul_eq K (e p) q
  refine ⟨φ.trans (MulAut.conj t),fun g => ?_⟩
  rw [mem_stabilizer_iff,mem_stabilizer_iff,MulEquiv.trans_apply,
    MulAut.conj_apply,← ht,mul_smul,inv_smul_smul,mul_smul,← he]
  exact ⟨fun e1 => by rw [e1], fun h => e.injective ((MulAction.injective t) h)⟩

theorem PairIso.action [IsPretransitive G X] [IsPretransitive K Y] (p : X) (q : Y)
    (h : PairIso (stabilizer G p) (stabilizer K q)) : ActionIso G X K Y := by
  obtain ⟨φ,hφ⟩ := h
  have same (a b : G) : a • p = b • p ↔ φ a • q = φ b • q := by
    rw [← diff_fix,← mem_stabilizer_iff,hφ,map_mul,map_inv,mem_stabilizer_iff,diff_fix]
  choose t ht using fun x => exists_smul_eq G p x
  let f (x : X) := φ (t x) • q
  have eq (a : G) : f (a • p) = φ a • q := (same _ _).mp (ht _)
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq'
      exact (ht x).symm.trans (((same _ _).mpr eq').trans (ht y))
    · intro y
      obtain ⟨b,rfl⟩ := exists_smul_eq K q y
      exact ⟨φ.symm b • p,by rw [eq,MulEquiv.apply_symm_apply]⟩
  refine ⟨φ,Equiv.ofBijective f bij,?_⟩
  intro a x
  change f (a • x) = φ a • f x
  obtain ⟨b,rfl⟩ := exists_smul_eq G p x
  rw [← mul_smul, eq, eq, map_mul, mul_smul]

/-- The exact identification rule between two parameters, without a chosen basepoint. -/
theorem cosets_iso (H : Subgroup G) (J : Subgroup K) :
    ActionIso G (G ⧸ H) K (K ⧸ J) ↔ PairIso H J := by
  let p : G ⧸ H := (1 : G)
  let q : K ⧸ J := (1 : K)
  have l : stabilizer G p = H := stabilizer_quotient H
  have r : stabilizer K q = J := stabilizer_quotient J
  exact ⟨fun h => by simpa only [l,r] using h.pair p q,
    fun h => PairIso.action p q (by rwa [l,r])⟩

theorem standard_cosets [IsPretransitive G X] (p : X) :
    ActionIso G (G ⧸ stabilizer G p) G X := by
  apply PairIso.action ((1 : G) : G ⧸ stabilizer G p) p
  rw [stabilizer_quotient]
  exact ⟨MulEquiv.refl G,fun _ => Iff.rfl⟩

/-- Existence in both directions. Completeness and absence of duplicates
up to isomorphism of marked groups are separate theorems. -/
theorem parametrization [Finite G] [Finite X] [Nontrivial X] :
    (IsPreprimitive G X ∧ FaithfulSMul G X ∧ ExactThree G X) ↔
      ∃ H : Subgroup G, Parameter H ∧ ActionIso G (G ⧸ H) G X := by
  constructor
  · intro h
    let _ := h.1
    let p : X := Classical.arbitrary X
    exact ⟨stabilizer G p,(primitive_test p).mpr h,standard_cosets p⟩
  · rintro ⟨H,h,iso⟩
    obtain ⟨_,prim,faithful,rc⟩ := (coset_test H).mp h
    exact ⟨iso.primitive,iso.faithful,iso.exact.mp rc⟩

end Klein
