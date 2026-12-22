module

public import CubicLifts.Estimate
public import CubicLifts.Incidences

/-! Explicit dimensions for the cubic and octic. No point-count estimate
or information about the number of useful slopes is assumed. -/

@[expose] public section
namespace CubicLifts
open Polynomial Finset Stepanov

theorem cubic_dimension : (∑ i : Fin 18, width 244 10 3 i.val) < 10*244+9*245 := by
  decide +kernel

theorem octic_dimension : (∑ i : Fin 19, width 248 13 8 i.val) < 13*248+9*252 := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime] {c : ZMod p × ZMod p}

theorem half_prime (hp : 503 ≤ p) : p = 2*(p/2)+1 := by
  have h := Nat.odd_iff.mp ((Fact.out : Nat.Prime p).odd_of_ne_two (by omega))
  omega

theorem base_smooth {K : Type} [Field K] (φ : ZMod p →+* K) (hs : smooth c) :
    smooth (pairMap φ c) := by
  have h := (map_ne_zero φ).mpr hs
  simpa only [smooth,pairMap,map_add,map_mul,map_pow,map_ofNat] using h

theorem minus_cubic (hp : 503 ≤ p) (hs : smooth c) :
    #{x | graph c x ^ (p/2) = -1}*18 ≤ p/2*3+(p*8+244) := by
  classical
  let φ := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  let S := univ.filter fun x => graph c x ^ (p/2) = -1
  obtain ⟨a,ha⟩ := graph_simple (base_smooth φ hs)
  have b := estimate (half_prime hp) ha (graph_degree _) (by decide) (by decide)
    (by omega) (by omega) (by omega) cubic_dimension (neg_ne_zero.mpr one_ne_zero)
    (S.image φ) (by
      intro r hr
      obtain ⟨x,_,rfl⟩ := mem_image.mp hr
      rw [← map_pow,ZMod.pow_card]) (by
      intro r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      have h := congrArg φ (mem_filter.mp hx).2
      simpa only [graph_eval,graph,pairMap,map_pow,map_add,map_mul,map_neg,map_one] using h)
  rw [card_image_of_injective _ φ.injective] at b
  change S.card*18 ≤ _
  omega

theorem plus_octic (hp : 503 ≤ p) (hs : smooth c) :
    #{m | octic c m ^ (p/2) = 1}*19 ≤ p*12+247 := by
  classical
  let φ := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  let S := univ.filter fun m => octic c m ^ (p/2) = 1
  have h₂ : (2:AlgebraicClosure (ZMod p)) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero φ).mpr (two_ne (p := p) (by omega))
  have h₃ : (3:AlgebraicClosure (ZMod p)) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero φ).mpr (three_ne (p := p) (by omega))
  obtain ⟨a,ha⟩ := octic_simple h₂ h₃ (base_smooth φ hs)
  have b := estimate (half_prime hp) ha (octic_degree (base_smooth φ hs)) (by decide) (by decide)
    (by omega) (by omega) (by omega) octic_dimension one_ne_zero
    (S.image φ) (by
      intro r hr
      obtain ⟨x,_,rfl⟩ := mem_image.mp hr
      rw [← map_pow,ZMod.pow_card]) (by
      intro r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      have h := congrArg φ (mem_filter.mp hx).2
      simpa only [octic_eval,octic,pairMap,map_pow,map_add,map_sub,map_mul,map_neg,map_one,
        map_ofNat] using h)
  rw [card_image_of_injective _ φ.injective] at b
  change S.card*19 ≤ _
  have := half_prime hp
  omega

theorem tail_density (hp : 500 ≤ p) (hs : smooth c) : 2*p ≤ 43*(useful c).card := by
  have hp' : 503 ≤ p := by
    by_contra! h
    have hh : p.Prime := Fact.out
    have odd := Nat.odd_iff.mp (hh.odd_of_ne_two (by omega))
    have e : p = 501 := by omega
    rw [e] at hh
    exact Nat.not_prime_of_mul_eq (show 3*167 = 501 by decide) (by decide) (by decide) hh
  have a := minus_cubic hp' hs
  have b := plus_octic hp' hs
  have h := incidence_inequality (by omega) hs
  omega

end CubicLifts
