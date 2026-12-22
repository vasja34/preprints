module

public import CubicLifts.LocalProfile

/-! Count solutions above a last-digit target. At even depth only zero
can occur. At odd depth exactly one finite-field square test remains. -/

@[expose] public section
namespace CubicLifts
open Finset
variable {p k r s : ℕ} [Fact p.Prime]

theorem stride_cancel {x y : Level p k} :
    stride p k*x = stride p k*y ↔ reduce p k x = reduce p k y := by
  rw [← sub_eq_zero,← sub_eq_zero (a := reduce p k x),← mul_sub,← map_sub]
  refine ⟨?_,stride_kills p k⟩
  generalize x-y = t
  rw [← ZMod.natCast_zmod_val t,stride,← Nat.cast_mul,map_natCast,
    ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]
  intro h
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : Nat.Prime p).pos (k+1))
    ((dvd_of_eq (pow_succ p (k+1)).symm).trans h)

theorem square_divides {x y : Level p k} (h : x^2 = stride p k*y) :
    p^(k+1) ∣ x.val^2 := by
  have e := congrArg (lower p k) h
  rw [map_mul,lower_stride,zero_mul,← ZMod.natCast_zmod_val x,← Nat.cast_pow,
    map_natCast,ZMod.natCast_eq_zero_iff] at e
  exact e

theorem even_root_dvd {a : ℕ} (h : p^(2*r+1) ∣ a^2) : p^(r+1) ∣ a := by
  have ht : (p^r)^2 ∣ a^2 := by
    rw [← pow_mul,Nat.mul_comm]
    exact (pow_dvd_pow p (by omega)).trans h
  obtain ⟨b,hb⟩ := (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp ht
  rw [hb,mul_pow,← pow_mul,Nat.mul_comm r 2,pow_succ p (2*r)] at h
  rw [pow_succ,hb]
  exact Nat.mul_dvd_mul_left _ ((Fact.out : Nat.Prime p).dvd_of_dvd_pow
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : Nat.Prime p).pos _) h))

def multiple (k r : ℕ) (i : Fin (p^s)) : Level p k := ↑(p^r*i.val : ℕ)

theorem multiple_val (h : r+s = k+2) (i : Fin (p^s)) :
    (multiple k r i).val = p^r*i.val := by
  apply ZMod.val_natCast_of_lt
  exact (Nat.mul_lt_mul_of_pos_left i.isLt (pow_pos (Fact.out : Nat.Prime p).pos _)).trans_eq
    ((pow_add p r s).symm.trans (congrArg (p^·) h))

theorem multiple_inj (h : r+s = k+2) :
    Function.Injective (multiple (p := p) (s := s) k r) := by
  intro i j he
  have e := congrArg ZMod.val he
  rw [multiple_val h,multiple_val h] at e
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : Nat.Prime p).pos _) e)

theorem multiple_preimage (h : r+s = k+2) (x : Level p k) (hx : p^r ∣ x.val) :
    ∃ i : Fin (p^s), multiple k r i = x := by
  obtain ⟨i,hi⟩ := hx
  have ht := x.val_lt
  have hl : i < p^s := by
    apply Nat.lt_of_mul_lt_mul_left (a := p^r)
    rw [← hi,← pow_add,h]
    exact ht
  exact ⟨⟨i,hl⟩,by rw [multiple]; simp only [← hi,ZMod.natCast_zmod_val]⟩

theorem even_square (h : k = 2*r) (y : Level p k) :
    squareCount (stride p k*y) = if reduce p k y = 0 then p^(r+1) else 0 := by
  have back (x : Level p k) (hx : x^2 = stride p k*y) :
      ∃ i : Fin (p^(r+1)), multiple k (r+1) i = x := by
    have hd := square_divides hx
    rw [show k+1 = 2*r+1 by omega] at hd
    exact multiple_preimage (by omega) _ (even_root_dvd hd)
  have forth (i : Fin (p^(r+1))) : multiple k (r+1) i ^ 2 = 0 := by
    rw [multiple,← Nat.cast_pow,ZMod.natCast_eq_zero_iff,mul_pow,← pow_mul,
      show (r+1)*2 = k+2 by omega]
    exact dvd_mul_right _ _
  split
  · next he =>
    have ez := stride_kills p k he
    rw [← Fintype.card_fin (p^(r+1)),← card_univ]
    symm
    refine card_bij (fun i _ => multiple k (r+1) i) ?_
      (fun _ _ _ _ hh => multiple_inj (by omega) hh) ?_
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _,(forth i).trans ez.symm⟩
    · intro x hx
      obtain ⟨i,e⟩ := back _ (mem_filter.mp hx).2
      exact ⟨i,mem_univ i,e⟩
  · next he =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have e := (mem_filter.mp hx).2
    obtain ⟨i,rfl⟩ := back x e
    rw [forth] at e
    exact he (by rw [← map_zero (reduce p k),← stride_cancel,mul_zero,e])

theorem scale_square_count (p r : ℕ) [Fact p.Prime] (z : ZMod p) :
    #{i : Fin (p^(r+1)) | (i.val : ZMod p)^2 = z} = squareCount z * p^r := by
  let e := (univ.filter (fun u : ZMod p => u^2 = z)) ×ˢ (univ : Finset (Fin (p^r)))
  have eq : e.card = squareCount z*p^r := by
    simp only [e,squareCount,card_product,card_univ,Fintype.card_fin]
  rw [← eq]
  symm
  let f (i : ZMod p × Fin (p^r)) : Fin (p^(r+1)) :=
    ⟨i.1.val+p*i.2.val,(digit_bound i.1.val_lt i.2.isLt).trans_eq (pow_succ' p r).symm⟩
  have red (i) : ((f i).val : ZMod p) = i.1 := by
    simp [f]
  refine card_bij (fun i _ => f i) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,by rw [red]; exact (mem_filter.mp (mem_product.mp hi).1).2⟩
  · intro i _ j _ h
    have h₁ := (red i).symm.trans ((congrArg (fun x : Fin (p^(r+1)) => (x.val : ZMod p)) h).trans
      (red j))
    have h₂ := congrArg Fin.val h
    simp only [f,h₁,add_right_inj] at h₂
    exact Prod.ext h₁ (Fin.ext (Nat.eq_of_mul_eq_mul_left (Fact.out : Nat.Prime p).pos h₂))
  · intro i hi
    have hn : i.val/p < p^r := by
      rw [Nat.div_lt_iff_lt_mul (Fact.out : Nat.Prime p).pos,← pow_succ]
      exact i.isLt
    refine ⟨(i.val,⟨_,hn⟩),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,
      mem_univ _⟩,Fin.ext ?_⟩
    simp only [f,ZMod.val_natCast,Nat.mod_add_div]

theorem odd_square (h : k+1 = 2*r) (y : Level p k) :
    squareCount (stride p k*y) = squareCount (reduce p k y) * p^r := by
  have hr : r+(r+1) = k+2 := by omega
  have test (i : Fin (p^(r+1))) :
      multiple k r i ^ 2 = stride p k*y ↔ (i.val : ZMod p)^2 = reduce p k y := by
    rw [multiple,← Nat.cast_pow,mul_pow,← pow_mul,Nat.mul_comm r 2,← h,Nat.cast_mul,
      ← show stride p k = (↑(p^(k+1) : ℕ) : Level p k) from rfl,stride_cancel,map_natCast,Nat.cast_pow]
  rw [← scale_square_count]
  symm
  refine card_bij (fun i _ => multiple k r i) ?_ (fun _ _ _ _ hh => multiple_inj hr hh) ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(test i).mpr (mem_filter.mp hi).2⟩
  · intro x hx
    have he := (mem_filter.mp hx).2
    have e := square_divides he
    rw [h,Nat.mul_comm 2 r,pow_mul] at e
    obtain ⟨i,rfl⟩ := multiple_preimage hr x ((Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp e)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(test i).mp he⟩,rfl⟩

end CubicLifts
