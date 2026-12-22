module

public import CubicLifts.MarkedBlock

/-! The unknown common offsets cancel. Away from the critical block
every position in a block has the same count in this residue class. -/

@[expose] public section
namespace CubicLifts
open Finset
variable {p k : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p}

theorem stride_range {x : Level p k} (h : lower p k x = 0) : ∃ t, x = stride p k*t := by
  rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff] at h
  obtain ⟨t,ht⟩ := h
  exact ⟨t,by rw [stride,← Nat.cast_mul,← ht,ZMod.natCast_zmod_val]⟩

theorem block_param (x y : Level p k) :
    lower p k y = lower p k x ↔ ∃ i, y = x+digit p k i := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := stride_range (x := y-x) (by rw [map_sub,h,sub_self])
    have he : stride p k*t = digit p k (reduce p k t) := by
      rw [digit,stride_cancel,map_natCast,ZMod.natCast_zmod_val]
    exact ⟨reduce p k t,by rw [← he,← ht,add_sub_cancel]⟩
  · rintro ⟨i,rfl⟩; simp [digit]

theorem square_scale {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    (x : R) {s : R} (hs : IsUnit s) : squareCount (s^2*x) = squareCount x := by
  symm
  refine card_bij (fun i _ => s*i) ?_ (fun _ _ _ _ h => hs.mul_left_cancel h) ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,by rw [mul_pow,(mem_filter.mp hi).2]⟩
  · intro z hz
    obtain ⟨u,hu⟩ := hs
    let i := ↑u⁻¹*z
    have e : s*i = z := by rw [← hu]; simp [i,← mul_assoc]
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,e⟩
    apply (show IsUnit s from ⟨u,hu⟩).pow 2 |>.mul_left_cancel
    rw [← mul_pow,e]
    exact (mem_filter.mp hz).2

theorem off_block_square (hp : 5 ≤ p) (u : Level p k) {x y : Level p k}
    (hx : lower p k x ≠ 0) (hy : lower p k y = lower p k x) :
    squareCount (u*y) = squareCount (u*x) := by
  obtain ⟨t,ht⟩ := stride_range (x := y-x) (by rw [map_sub,hy,sub_self])
  have hn : x.val ≠ 0 := by intro h; apply hx; rw [(ZMod.val_eq_zero x).mp h,map_zero]
  obtain ⟨r,v,hv,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p (Fact.out : Nat.Prime p).ne_one
  have hr : r < k+1 := by
    by_contra! hb
    apply hx
    rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff,he]
    exact (pow_dvd_pow _ hb).trans (dvd_mul_right _ _)
  obtain ⟨w,hw⟩ := (level_map p k).unit (a := (v : Level p k)) (by
    rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]; exact hv)
  let b : Level p k := ↑(p^(k+1-r) : ℕ)*t*↑w⁻¹
  have hb : reduce p k b = 0 := by
    have e : reduce p k (↑(p^(k+1-r) : ℕ)) = 0 := by
      rw [map_natCast,ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self p (by omega)
    unfold b; rw [map_mul,map_mul,e,zero_mul,zero_mul]
  have hxb : x*b = stride p k*t := by
    have e : x = (↑(p^r : ℕ) : Level p k)*w := by
      rw [hw,← Nat.cast_mul,← he,ZMod.natCast_zmod_val]
    have h : (↑(p^r : ℕ) : Level p k)*↑(p^(k+1-r) : ℕ) = stride p k := by
      rw [← Nat.cast_mul,← pow_add,Nat.add_sub_of_le hr.le]; rfl
    rw [e,← h]; unfold b
    linear_combination (↑(p^r : ℕ) : Level p k)*↑(p^(k+1-r) : ℕ)*t*w.mul_inv
  obtain ⟨s,hs,hs'⟩ := unit_square (level_map p k) (two_ne hp)
    (u := 1) (v := 1+b) (by simp) (by simp [hb])
  have he' : u*y = s^2*(u*x) := by
    rw [mul_one] at hs'
    rw [hs']
    linear_combination u*ht - u*hxb
  rw [he',square_scale _ ((level_map p k).unit (by rw [hs]; exact one_ne_zero))]

theorem Mark.off_block (U : Mark k a) (c : Lifts k a) {x y : Level p k}
    (hx : reduce p k x = U.base) (hy : lower p k y = lower p k x)
    (ht : lower p k x ≠ lower p k (U.height c).val) :
    profile c.val U.d y = profile c.val U.d x := by
  obtain ⟨u,_,h⟩ := U.normal_profile
  have he : reduce p k y = U.base := by
    obtain ⟨i,rfl⟩ := (block_param x y).mp hy
    simp [hx]
  rw [U.background_count c hx,U.background_count c he,h c x hx,h c y he]
  exact congrArg (U.background+·) (off_block_square U.hp u
    (by rw [map_sub]; exact sub_ne_zero.mpr ht) (by rw [map_sub,map_sub,hy]))

end CubicLifts
