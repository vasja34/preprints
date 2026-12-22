module

public import CubicLifts.Harmonic

/-! Here k counts digits beyond the initial two, so k = 0 means depth two. -/
@[expose] public section
namespace CubicLifts

variable (p k : ℕ) [Fact p.Prime]

abbrev Level (p k : ℕ) := ZMod (p^(k+2))

def reduce : Level p k →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega : k+2 ≠ 0)) _

def lower : Level p k →+* ZMod (p^(k+1)) :=
  ZMod.castHom (pow_dvd_pow p (by omega : k+1 ≤ k+2)) _

def stride : Level p k := ↑(p^(k+1) : ℕ)

def last (t : Level p k) : Level p k :=
  ↑((p^(k+1)) * (p-1) + (lower p k t).val : ℕ)

theorem level_map : LocalMap (reduce p k) := by
  constructor
  · exact ZMod.castHom_surjective _
  · intro a ha
    rw [← ZMod.natCast_zmod_val a] at ha ⊢
    rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff] at ha
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : Nat.Prime p)
      (Nat.succ_pos (k+1))).mpr ha

theorem stride_lt : p^(k+1) < p^(k+2) :=
  pow_lt_pow_right₀ (Fact.out : Nat.Prime p).one_lt (Nat.lt_succ_self _)

theorem stride_ne : stride p k ≠ 0 := by
  rw [stride,ne_eq,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (pow_pos (Fact.out : Nat.Prime p).pos _) (stride_lt p k)

omit [Fact p.Prime] in
@[simp] theorem lower_stride : lower p k (stride p k) = 0 := by
  rw [stride,map_natCast,CharP.cast_eq_zero]

@[simp] theorem reduce_stride : reduce p k (stride p k) = 0 := by
  rw [stride,map_natCast,ZMod.natCast_eq_zero_iff]
  exact dvd_pow_self p (Nat.succ_ne_zero _)

theorem stride_kills {x : Level p k} (hx : reduce p k x = 0) : stride p k * x = 0 := by
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [map_natCast,ZMod.natCast_eq_zero_iff] at hx
  rw [stride,← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  exact dvd_trans (dvd_of_eq (pow_succ p (k+1))) (mul_dvd_mul_left _ hx)

theorem totient_split : (p^(k+2)).totient + p^(k+1) = p^(k+2) := by
  rw [Nat.totient_prime_pow (Fact.out : Nat.Prime p) (by omega), show k+2-1=k+1 by omega,
    ← Nat.mul_succ, show (p-1).succ=p by have := (Fact.out : Nat.Prime p).pos;omega]
  exact (pow_succ _ _).symm

theorem last_eq {t : Level p k} (ht : (p^(k+2)).totient ≤ t.val) : last p k t = t := by
  have hq := totient_split p k
  have hm : (lower p k t).val = t.val - (p^(k+2)).totient := by
    suffices h : lower p k t = ↑(t.val - (p^(k+2)).totient) by
      rw [h,ZMod.val_natCast_of_lt (by have := t.val_lt; omega)]
    have hd : lower p k (↑((p^(k+2)).totient) : Level p k) = 0 := by
      rw [map_natCast,ZMod.natCast_eq_zero_iff,Nat.totient_prime_pow
        (Fact.out : Nat.Prime p) (by omega),show k+2-1=k+1 by omega]
      exact dvd_mul_right _ _
    rw [← map_natCast (lower p k),Nat.cast_sub ht,ZMod.natCast_zmod_val,map_sub,hd,sub_zero]
  unfold last
  rw [hm,← show (p^(k+2)).totient = p^(k+1)*(p-1) from
    Nat.totient_prime_pow (Fact.out : Nat.Prime p) (by omega),Nat.add_sub_of_le ht,
    ZMod.natCast_zmod_val]

def coordinates (c d : Level p k × Level p k) (t : Level p k) : ℤ :=
  (profile c d t : ℤ) - (profile c d (last p k t) : ℤ)

theorem coordinates_evaluate (c d : Level p k × Level p k) :
    amplitude (coordinates p k c d) = harmonic c d := by
  let n : Level p k → ℤ := fun t => profile c d t
  change amplitude (n - n ∘ last p k) = harmonic c d
  rw [amplitude_sub,invariant_vanishes (n := n ∘ last p k) (stride_ne p k) (by
    intro t; simp [last]),sub_zero,harmonic_profile]

theorem harmonic_iff (c c' d : Level p k × Level p k) :
    harmonic c d = harmonic c' d ↔ coordinates p k c d = coordinates p k c' d := by
  rw [← coordinates_evaluate p k c d,← coordinates_evaluate p k c' d]
  refine ⟨fun h => ?_,fun h => congrArg _ h⟩
  apply sub_eq_zero.mp
  funext t
  exact coordinate_unique _ ((amplitude_sub _ _).trans (sub_eq_zero.mpr h))
    (fun x hx => by simp [coordinates,last_eq p k hx]) t

theorem equal_shift {c c' d : Level p k × Level p k} (h : harmonic c d = harmonic c' d)
    (t w : Level p k) (hw : lower p k t = lower p k w) :
    (profile c d t : ZMod 2) - (profile c d w : ZMod 2) =
      (profile c' d t : ZMod 2) - (profile c' d w : ZMod 2) := by
  have hl : last p k t = last p k w := by simp [last,hw]
  have he := (harmonic_iff p k c c' d).mp h
  have h₁ := congrFun he t
  have h₂ := congrFun he w
  unfold coordinates at h₁ h₂
  rw [hl] at h₁
  have hi : (profile c d t : ℤ) - (profile c d w : ℤ) =
      (profile c' d t : ℤ) - (profile c' d w : ℤ) := by omega
  simpa using congrArg (fun z : ℤ => (z : ZMod 2)) hi

end CubicLifts
