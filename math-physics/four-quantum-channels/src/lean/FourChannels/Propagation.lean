module

public import FourChannels.Bits
public import FourChannels.Normalization
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

@[expose] public section
noncomputable section

namespace FourChannels
open Equiv SimpleGraph

variable {W : Type} {U : Table W} {δ η : ℝ}

/-- Uniform error on one prescribed permutation of the word basis. -/
def Defect (U : Table W) (p : Perm W) (δ : ℝ) : Prop :=
  ∀ x, ‖U (x.map p) - U x‖ ≤ δ

theorem Covariant.exact {p : Perm W} (h : Covariant U p) : Defect U p 0 :=
  fun x => by rw [h x, sub_self, norm_zero]

theorem Defect.weaken {p : Perm W} (h : Defect U p δ) (hv : δ ≤ η) : Defect U p η :=
  fun x => (h x).trans hv

theorem Defect.mul {p q : Perm W} (hp : Defect U p δ) (hq : Defect U q η) :
    Defect U (p*q) (δ+η) := by
  intro x
  rw [← dist_eq_norm_sub]
  refine (dist_triangle _ (U (x.map q)) _).trans ?_
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  exact add_le_add (hp (x.map q)) (hq x)

theorem Defect.inv {p : Perm W} (hp : Defect U p δ) : Defect U p⁻¹ δ := by
  intro x
  rw [norm_sub_rev]
  simpa using hp (x.map p.symm)

theorem Defect.pow {p : Perm W} (h : Defect U p δ) (k : ℕ) :
    Defect U (p^k) (k*δ) := by
  induction k with
  | zero =>
    intro x
    rw [pow_zero,show x.map ((1 : Perm W) : W → W) = x from rfl]
    simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

def proximity (U : Table W) (δ : ℝ) : SimpleGraph (Quad W) where
  Adj x y := x ≠ y ∧ ‖U x - U y‖ ≤ δ
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,by rw [norm_sub_rev]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def routed (U : Table W) (δ : ℝ) : Subgroup (Perm W) where
  carrier := {p : Perm W | ∀ x : Quad W, (proximity U δ).Reachable (x.map p) x}
  one_mem' _ := Reachable.rfl
  mul_mem' {p q} hp hq x := (hp (x.map q)).trans (hq x)
  inv_mem' {p} hp x := by simpa using (hp (x.map p.symm)).symm

theorem Defect.routes {p : Perm W} (h : Defect U p δ) : p ∈ routed U δ := by
  intro x
  by_cases e : x.map p = x
  · rw [e]
  · exact Adj.reachable (G := proximity U δ) ⟨e,h x⟩

theorem path_bound {x y : Quad W} (p : (proximity U δ).Walk x y) :
    ‖U x - U y‖ ≤ p.length * δ := by
  induction p with
  | nil => simp
  | @cons x y z e w ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
      ← dist_eq_norm_sub]
    refine (dist_triangle _ (U y) _).trans ?_
    rw [dist_eq_norm_sub,dist_eq_norm_sub]
    exact add_le_add e.2 ih

theorem propagated [Fintype W] (hδ : 0 ≤ δ) (h : Covers (routed U δ)) :
    PatternError U (((Fintype.card W : ℝ)^4-1)*δ) := by
  intro x y e
  obtain ⟨p,hp,rfl⟩ := h x y e
  obtain ⟨v,hv⟩ := (hp x).symm.exists_isPath
  refine (path_bound v).trans (mul_le_mul_of_nonneg_right ?_ hδ)
  have le := hv.length_lt
  rw [quad_card] at le
  rw [le_sub_iff_add_le]
  exact_mod_cast le

theorem grid_error {d : ℕ} [NeZero d] {T : Table (Fin d)} (hd : 3 ≤ d)
    (hδ : 0 ≤ δ) (h : Defect (square T) (gridShift d) δ) :
    PatternError (square T) (((d : ℝ)^8-1)*δ) := by
  have e := propagated hδ
    (grid_covers hd h.routes (((square_exchange T).exact.weaken hδ).routes))
  simpa [Grid, ← sq, ← pow_mul] using e

end FourChannels
