module

public import SmithLayers.TransposeDefect
public import SmithLayers.Nullity
public import SmithLayers.ExtraData
public import SmithLayers.Reassemble

@[expose] public section

noncomputable section
namespace SmithLayers.Pins

open SmithLayers.Integral SmithLayers.Measure SmithLayers.Tensor SmithLayers.Weighted

set_option synthInstance.maxSize 256

theorem reverse_pair {M : Type} [AddCommGroup M] {A B : AddSubgroup M}
    (h : Separated A B) : Separated B A := ⟨h.1.symm,by rw [sup_comm];exact h.2⟩

variable {n k : ℕ}

def original (n : ℕ) (p : Chain k) := index
  (columns (first (small n))) (columns (second (small n))) (columns (diagLine n)) p
def dual (n : ℕ) (p : Chain k) := index
  (perp (first (small n))) (perp (second (small n))) (perp (diagLine n)) p

theorem pin_indices (h : 1 ≤ n) (p : Chain k) {m : ℕ} (a : p.a (Fin.last k) = m) :
    original n p = m^free (entries n) ∧
    dual n p = contribution (entries n) m * original n p := by
  classical
  obtain ⟨x,y,z,xy,zx,zy⟩ := weighted_cuts n
  let q := padded (Outside n) Empty (entries n)
  have v : free q = free (entries n) := by unfold q; rw [pad_free,Fintype.card_empty,zero_add]
  have f : original n p = m ^ free (entries n) := by
    have e := primal_equiv x y z xy.1 zx.1.symm zy.1.symm
    rw [original,index_eq,a,diagLine]
    refine (Nat.card_congr (transportMod e m).toEquiv).trans ?_
    exact (kernel_mod (ambient_smith h).1 m).trans (congrArg (m ^ ·) v)
  refine ⟨f,?_⟩
  have d := dual_equiv x y z xy (reverse_pair zx) (reverse_pair zy)
  rw [dual,index_eq,a,diagLine,f]
  refine (Nat.card_congr (transportMod d m).toEquiv).trans ?_
  exact (mod_transpose (ambient_smith h).1 m).trans
    (congrArg₂ (· * ·) (pad_product _ _ _ _) (congrArg (m ^ ·) v))

theorem five_nullity : free (entries 4) = 42 := by
  erw [entries,pad_free,cut_five.2.2.2.1,base_five,free,active_sum,Fin.sum_univ_three,Fintype.card_fin]
  decide

theorem five_gcd : contribution (entries 4) 10 = 250 := by
  erw [entries,pad_product,base_five,contributions,Fin.prod_univ_three]
  decide

theorem five_ratio (p : Chain k) (a : p.a (Fin.last k) = 10) :
    original 4 p = 10^42 ∧ dual 4 p = 250 * original 4 p := by
  have t := pin_indices (n:=4) (by decide) p a
  exact ⟨t.1.trans (congrArg (10 ^ ·) five_nullity),
    t.2.trans (congrArg (· * original 4 p) five_gcd)⟩

open SmithLayers.Extra in
theorem pair_readings (j : ℕ) :
    Nat.log 3 (Nat.card (Mod (Coker (cut 4 pairs)) (3^j))) = 172*j+min j 2 := by
  rw [mod_coker with_pairs.1,long,pad_product,pad_active,cut_five.2.1,cut_five.2.2.1,
    active_sum,Fin.sum_univ_four,contributions,Fin.prod_univ_four]
  have e : (3^j).gcd 5 = 1 := by
    exact ((show Nat.Coprime 3 5 by decide).pow_left j).gcd_eq_one
  have r : (3^j).gcd 90 = 3^min j 2 := by
    have z := prime_gcd three j 90
    have g : padicValInt three.val 90 = 2 := by change padicValInt 3 90 = 2;simpa using exponent 0
    rw [g,ite_eq_right (show (90:ℤ) ≠ 0 by decide)] at z
    exact z
  norm_num [factors,e,r]
  rw [←pow_mul,←pow_add,add_comm (min j 2),mul_comm j,Nat.log_pow Nat.prime_three.one_lt]

theorem locate_two :
    let f := fun j => Nat.log 3 (Nat.card (Mod (Coker (cut 4 Extra.pairs)) (3^j)))
    f 1 = 173 ∧ f 2 = 346 ∧ f 3 = 518 ∧ 2*f 2 - f 1 - f 3 = 1 := by
  simp only [pair_readings]
  decide

/-- The quotient used by the direct-sum pins is the subgroup quotient of §8. -/
def defect_identification {M : Type} [AddCommGroup M] (A B C : Submodule ℤ M) :
    Defect A.toAddSubgroup B.toAddSubgroup C.toAddSubgroup ≃+ Duality.Triple A B C := by
  unfold Defect old domain
  rw [←Duality.under_sum]
  change (↥(A ⊓ (B ⊔ C)) ⧸
    ((A ⊓ B).toAddSubgroup ⊔ (A ⊓ C).toAddSubgroup).addSubgroupOf
      (A ⊓ (B ⊔ C)).toAddSubgroup) ≃+ _
  rw [←Duality.under_sum]
  exact AddEquiv.refl _

theorem ratio_at_five (p : Chain k) (h : p.a (Fin.last k) = 10) :
    dual 4 p / original 4 p = 250 := by
  obtain ⟨a,b⟩ := five_ratio p h
  rw [b,Nat.mul_div_cancel _ (by rw [a];positivity)]

end SmithLayers.Pins
