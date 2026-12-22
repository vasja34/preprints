module

public import CubicLifts.Diagonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Impose the central equations by linear algebra. It suffices to kill
coefficients at or above the degree of the common factor. -/

@[expose] public section
namespace CubicLifts.Stepanov
open Polynomial Finset

variable {K : Type} [Field K] {A B T E p n d D : ℕ}

def width (A B d l : ℕ) := A+B-1+((l+1)/2)*d-l
abbrev Rows (A B d D : ℕ) := Σ l : Fin D, Fin (width A B d l.val)

noncomputable def conditions (F : K[X]) (p n A B T E d D : ℕ) (a z : K) :
    Weights K A B T E →ₗ[K] (Rows A B d D → K) where
  toFun w i := (mixed F p n a z w ((i.1.val+1)/2) (i.1.val/2)).coeff
    ((n-(i.1.val+1)/2)*d + i.2.val)
  map_add' u v := by
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mixed, block, map_add, add_mul,
      Finset.sum_add_distrib, coeff_add, mul_add]
    ring
  map_smul' c v := by
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mixed, block, map_mul, mul_assoc, ← Finset.mul_sum, coeff_add, coeff_C_mul, mul_add]
    ring

theorem vanish {F : K[X]} (hd : F.natDegree = d) (hab : D+2 ≤ A+B) (he : T+E ≤ A+B)
    (hD : D ≤ n) {a z : K} {w : Weights K A B T E}
    (hw : w ∈ (conditions F p n A B T E d D a z).ker)
    (l : ℕ) (hl : l < D) : mixed F p n a z w ((l+1)/2) (l/2) = 0 := by
  let j := (l+1)/2
  let k := l/2
  have hj : j ≤ n := by unfold j; omega
  have hk : k ≤ j := by unfold j k; omega
  have hjk : j+k = l := by unfold j k; omega
  let Q := mixed F p n a z w j k
  change Q = 0
  by_contra hn
  have lo := natDegree_le_of_dvd (mixed_factor F p n a z w j k hk) hn
  rw [natDegree_pow,hd,Nat.sub_mul] at lo
  have hi : Q.natDegree ≤ n*d+A+B-2-l := by
    have h₁ := block_degree F p 0 n a w.1 j k
    have h₂ := block_degree F p n 0 a w.2 j k
    rw [hd,zero_add,hjk] at h₁
    rw [hd,add_zero,hjk] at h₂
    exact (natDegree_add_le _ _).trans
      (max_le h₁ ((natDegree_C_mul_le _ _).trans (h₂.trans (by omega))))
  let t := Q.natDegree - (n-j)*d
  have ht : t < width A B d l := by
    change _ ≤ Q.natDegree at lo
    have h := Nat.mul_le_mul_right d hj
    unfold t width
    rw [Nat.sub_mul]
    change _ < A+B-1+j*d-l
    omega
  have hc : Q.coeff ((n-j)*d + t) = 0 :=
    congrFun (LinearMap.mem_ker.mp hw) ⟨⟨l,hl⟩,⟨t,ht⟩⟩
  have hq : (n-j)*d ≤ Q.natDegree := by rw [Nat.sub_mul]; exact lo
  rw [show (n-j)*d+t = Q.natDegree from Nat.add_sub_of_le hq, coeff_natDegree] at hc
  exact leadingCoeff_ne_zero.mpr hn hc

theorem auxiliary {F : K[X]} (hd : F.natDegree = d) (hab : D+2 ≤ A+B) (he : T+E ≤ A+B)
    (hD : D ≤ n) (p : ℕ) (a z : K)
    (dim : (∑ i : Fin D, width A B d i.val) < B*A+E*T) :
    ∃ w : Weights K A B T E, w ≠ 0 ∧ ∀ l < D, mixed F p n a z w l 0 = 0 := by
  have hk : (conditions F p n A B T E d D a z).ker ≠ ⊥ := by
    intro contra
    have bad := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp contra)
    simp only [Weights, Box, Rows, Module.finrank_prod, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_sigma] at bad
    exact Nat.not_le_of_lt dim bad
  obtain ⟨w, hw, hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨w, hw', fun l hl => across_diagonal _ (mixed_next F p n a z w)
    (vanish hd hab he hD hw) l 0 hl⟩

end CubicLifts.Stepanov
