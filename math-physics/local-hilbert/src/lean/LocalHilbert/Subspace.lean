module

public import LocalHilbert.Reciprocal
public import Mathlib

/-! From a subspace closed under taking the *set* of inverses, without
assuming that the inversion function is additive. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset Module
open scoped Classical
variable {k : ℕ} {R : Type} [AddCommGroup R] [Fintype R]
variable {T : R →+ Mat k}

theorem max_width (hk : 0 < k) (ht : Free T) : width R ≤ size k := by
  let v : Vec k := fun _ => 1
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0,hk⟩)
  have hi : Function.Injective (fun a => T a v) := by
    intro a b hab
    change T a v = T b v at hab
    by_contra hne
    obtain ⟨e,he⟩ := ht _ (sub_ne_zero.mpr hne)
    have hz : T (a-b) v = 0 := by rw [map_sub,LinearMap.sub_apply,hab,sub_self]
    rw [he,LinearEquiv.coe_toLinearMap] at hz
    exact hv (e.map_eq_zero_iff.mp hz)
  have hh := Fintype.card_le_of_injective _ hi
  rw [vec_card] at hh
  unfold width size
  exact_mod_cast hh

def directions (L : Submodule Bit (Mat k)) : L →+ Mat k := L.subtype.toAddMonoidHom

theorem invertible_of_full {D : Mat k} (h : rank D = k) : IsUnit D := by
  have he : LinearMap.range D = ⊤ := Submodule.eq_top_of_finrank_eq
    (h.trans (by simp [Vec]))
  exact (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr
    (LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp he)))

theorem inverse_set {L P : Submodule Bit (Mat k)} (hT : Free (R:=↥L) (directions L))
    (hp : Ring.inverse '' (L : Set (Mat k)) = P) :
    ∃ S : L →+ Mat k, Free (R:=↥L) S ∧ Reciprocal (R:=↥L) (directions L) S := by
  have hu (x : Mat k) (h : x ∈ L) (hx : x ≠ 0) : IsUnit x :=
    invertible_of_full (free_one hT (a:=⟨x,h⟩) (fun e => hx (congrArg Subtype.val e)))
  have hi : Set.InjOn Ring.inverse (L : Set (Mat k)) := by
    have he (x : Mat k) (h : x ∈ L) : Ring.inverse (Ring.inverse x) = x := by
      by_cases hx : x = 0
      · simp [hx]
      exact Ring.inverse_inverse (hu x h hx)
    exact fun x hx y hy h => by rw [←he x hx,←he y hy,h]
  have hi' : Set.BijOn Ring.inverse (L : Set (Mat k)) P := by
    rw [←hp]
    exact ⟨Set.mapsTo_image _ _,hi,Set.surjOn_image _ _⟩
  have heq : Fintype.card L = Fintype.card P := Fintype.card_congr (hi'.equiv _)
  rw [Module.card_eq_pow_finrank (K:=Bit),Module.card_eq_pow_finrank (K:=Bit) (V:=P)] at heq
  let := Module.Free.of_divisionRing Bit ↥L
  let := Module.Free.of_divisionRing Bit ↥P
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    ((Nat.pow_right_inj (Fintype.one_lt_card (α:=Bit))).mp heq)
  refine ⟨(directions P).comp e.toAddEquiv.toAddMonoidHom,?_,?_⟩
  · intro a ha
    have hn : (e a).val ≠ 0 := fun h => ha (e.map_eq_zero_iff.mp (Subtype.ext h))
    obtain ⟨x,hx,h⟩ := hi'.surjOn (e a).property
    have hx' : x ≠ 0 := fun h₀ => hn (h.symm.trans (by rw [h₀,Ring.inverse_zero]))
    obtain ⟨u,rfl⟩ := hu x hx hx'
    exact ⟨LinearMap.GeneralLinearGroup.toLinearEquiv (u⁻¹),h.symm.trans (Ring.inverse_unit _)⟩
  · intro a ha
    let y : P := ⟨Ring.inverse a.val,hi'.mapsTo a.property⟩
    obtain ⟨b,hb⟩ := e.surjective y
    have hc := hu a.val a.property (fun h => ha (Subtype.ext h))
    have hne : y.val ≠ 0 := by
      change Ring.inverse a.val ≠ 0
      intro hz
      have hu' := Ring.inverse_inverse hc
      rw [hz,Ring.inverse_zero] at hu'
      exact ha (Subtype.ext hu'.symm)
    refine ⟨b,fun hb' => hne ?_,?_⟩
    · apply congrArg Subtype.val (show y = (0 : P) from ?_)
      exact hb.symm.trans ((congrArg e hb').trans (map_zero e.toLinearMap))
    · change (e b).val * a.val = 1
      rw [hb]
      exact Ring.inverse_mul_cancel _ hc
theorem family_min [Nontrivial R] (hT : Free T) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : Mat k → H} {b : ℝ} (hs : Short f b) :
    ∃ a, a ≠ 0 ∧ ∃ B, dist (f (B+T a)) (f B)^2 ≤ factor R k * b := by
  by_contra! bad
  let w (a : R) := nz a * Fintype.card (Mat k) * (factor R k * b)
  have hl (a : R) (ha : a ≠ 0) : w a < energy f (T a) := by
    have hb := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun B _ => bad a ha B)
    simpa [w,nz,ha,energy] using hb
  have hg (a : R) (_ : a ∈ univ) : w a ≤ energy f (T a) := by
    by_cases ha : a = 0
    · simp [ha,w,nz,energy]
    exact (hl a ha).le
  obtain ⟨a,ha⟩ := exists_ne (0:R)
  have up := family_mean hT hs
  have hn := sum_lt_sum hg ⟨a,mem_univ _,hl a ha⟩
  simp only [w,←sum_mul,nz_sum] at hn
  exact not_lt_of_ge up hn

theorem subset_sharp {L P : Submodule Bit (Mat k)} [Nontrivial L]
    (hk : 0 < k) (hT : Free (R:=↥L) (directions L)) (hp : Ring.inverse '' (L : Set (Mat k)) = P) :
    ∃ f : Mat k → Panel L k, Short f 1 ∧
      ∀ a : L, a ≠ 0 → ∀ B, dist (f (B+a.val)) (f B)^2 = factor L k := by
  obtain ⟨S,hS,hr⟩ := inverse_set hT hp
  exact family_sharp hk hT hS hr

end LocalHilbert
