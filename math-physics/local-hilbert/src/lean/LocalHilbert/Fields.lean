module

public import LocalHilbert.Reciprocal
public import Mathlib

/-! Reciprocal examples at every divisor of the binary dimension. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset Module
open scoped Classical
variable {k : ℕ} {R : Type} [AddCommGroup R] [Fintype R]
variable {T : R →+ Mat k}

section
variable {K : Type} [Field K]

theorem scalar_free (f : K →+* Mat k) : Free f.toAddMonoidHom := by
  intro a ha
  obtain ⟨u,hu⟩ := (isUnit_iff_ne_zero.mpr ha).map f
  exact ⟨LinearMap.GeneralLinearGroup.toLinearEquiv u,hu.symm⟩

theorem scalar_reciprocal (f : K →+* Mat k) :
    Reciprocal f.toAddMonoidHom f.toAddMonoidHom := by
  intro a ha
  refine ⟨a⁻¹,inv_ne_zero ha,?_⟩
  change f a⁻¹ * f a = 1
  rw [←map_mul,inv_mul_cancel₀ ha,map_one]
end

theorem at_divisor {d : ℕ} (hd : 0 < d) (h : d ∣ k) :
    ∃ T : GaloisField 2 d →+ Mat k, Free T ∧ Reciprocal T T := by
  obtain ⟨r,hr⟩ := h
  let K := GaloisField 2 d
  have he : Module.finrank Bit (Fin r → K) = Module.finrank Bit (Vec k) := by
    rw [Module.finrank_pi_fintype,Module.finrank_pi]
    simp [K,Bit,GaloisField.finrank 2 hd.ne',hr,Nat.mul_comm]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq he
  let f : K →+* Mat k := (e.conjAlgEquiv Bit).toRingEquiv.toRingHom.comp
    (Algebra.lsmul Bit Bit (Fin r → K) (A:=K)).toRingHom
  exact ⟨f.toAddMonoidHom,scalar_free f,scalar_reciprocal f⟩

noncomputable scoped instance fieldFinite (d : ℕ) : Fintype (GaloisField 2 d) :=
  Fintype.ofFinite _

theorem field_width {d : ℕ} (hd : 0 < d) : width (GaloisField 2 d) = size d := by
  rw [width,←Nat.card_eq_fintype_card,GaloisField.card 2 _ hd.ne',size]
  norm_cast

theorem at_maximum (hk : 0 < k) : factor (GaloisField 2 k) k = 2*(1-1/size k) := by
  have := size_pos k
  rw [factor,field_width hk,show (size k-1)*size k+size k = size k^2 by ring]
  field_simp

end LocalHilbert
