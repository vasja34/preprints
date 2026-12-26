module

public import SmithLayers.Retain
public import SmithLayers.UnitPivots
public import Mathlib.Data.ZMod.QuotientRing

@[expose] public section

noncomputable section
namespace SmithLayers.Controls

open SmithLayers.Integral SmithLayers.Weighted Matrix
variable {n h : ℕ}

theorem bound_ne (b : 3 ≤ n) : modulus n ≠ 0 :=
  Nat.mul_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero n)) (Nat.choose_pos (by omega)).ne'

def primePart (m : ℕ) (p : m.primeFactors) := p.val ^ m.factorization p.val

/-- Each prime power is allowed a separate modular solution. -/
theorem separate_tests (b : 3 ≤ n) (x : Fin 3 → ℤ) :
    x ∈ columns (rows n) ↔ ∀ p : (modulus n).primeFactors,
      ∃ y, act (rows n) y = reduce (primePart (modulus n) p) x := by
  constructor
  · rintro ⟨z,rfl⟩ p
    exact ⟨reduce _ z,reduction_action _ _ _⟩
  intro a
  choose y s using a
  let e := ZMod.equivPi (modulus n) (bound_ne b)
  let v (j : Pairs n) := e.symm (fun p => y p j)
  have h : act (rows n) v = reduce (modulus n) x := by
    funext i
    apply e.injective
    funext p
    change e (∑ j, rows n i j • v j) p = e (x i : ZMod (modulus n)) p
    rw [map_sum,map_intCast,Finset.sum_apply]
    have ve (j : Pairs n) : e (v j) = (fun p => y p j) := e.apply_symm_apply _
    simp only [map_zsmul,ve,Pi.intCast_apply]
    exact congrFun (s p) i
  apply (recover b x).mpr
  refine ⟨reps v,?_⟩
  rw [← rep v, reduction_action] at h
  exact fun i => congrFun h.symm i

variable {B E : Type} [Fintype B] (p : Nat.Primes) (L : Matrix E B ℤ)

/-- The representative in the divided block is L x. -/
theorem on_divided (x : Fix p.val ((p.val : ℤ) • L)) :
    beta p ((p.val : ℤ) • L) x =
      (↑(act L x.val) : Output ((p.val : ℤ) • L) (ZMod p.val)) := by
  have t : act L x.val = reduce p.val (L.mulVec (reps x.val)) :=
    by rw [← reduction_action,rep]
  rw [t]
  exact obstruction_on _ _ _ _ _ (rep x.val) (smul_mulVec _ _ _)

theorem divided_zero (x : B → ZMod p.val) : act ((p.val : ℤ) • L) x = 0 := by
  rw [← rep x, reduction_action,smul_mulVec,vanishes]
  exact ⟨_,rfl⟩

/-- Subtraction of any one lift identifies the fibre with the first kernel. -/
theorem lift_fibre (x : Fix p.val L) (h : beta p L x = 0) :
    Nat.card {z : Fix (p.val^2) L // projection p L z = x} = Nat.card (Fix p.val L) := by
  have hx : x ∈ (projection p L).range := by rw [exact_lift]; exact h
  obtain ⟨u,rfl⟩ := hx
  refine Eq.trans ?_ (Nat.card_congr (Equiv.ofBijective _ (insertion_bijective p L))).symm
  refine Nat.card_congr ⟨fun z => ⟨z.val - u, ?_⟩, fun k => ⟨k.val + u, ?_⟩,
    fun z => Subtype.ext (sub_add_cancel _ _), fun k => Subtype.ext (add_sub_cancel_right _ _)⟩
  · rw [AddMonoidHom.mem_ker, map_sub, z.property,sub_self]
  · rw [map_add, AddMonoidHom.mem_ker.mp k.property,zero_add]

end SmithLayers.Controls
