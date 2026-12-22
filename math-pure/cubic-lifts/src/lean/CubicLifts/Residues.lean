module

public import CubicLifts.OtherBlocks

/-! Products and conjugates of labelled pieces. Independence of different
residues follows from the integral basis, without a choice of argument for
a complex number. -/

@[expose] public section
namespace CubicLifts
open Finset ComplexConjugate
variable {p k : ℕ} [Fact p.Prime]

theorem amplitude_add (n m : Level p k → ℤ) :
    amplitude (n+m) = amplitude n + amplitude m := by
  simp only [amplitude,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

theorem zero_shift (n : Level p k → ℤ) (he : amplitude n = 0) (t : Level p k) :
    n (t + stride p k) = n t := by
  let b := n ∘ last p k
  have hb : amplitude b = 0 := invariant_vanishes (stride_ne p k) (by intro x;simp [b,last])
  have h := coordinate_unique (n-b) (by rw [amplitude_sub,he,hb,sub_zero])
    (by intro x hx; simp [b,last_eq p k hx])
  have h₁ := h (t+stride p k)
  have h₂ := h t
  simp only [Pi.sub_apply,sub_eq_zero,b,Function.comp_apply,last,map_add,lower_stride,add_zero]
    at h₁ h₂
  exact h₁.trans h₂.symm

def Localized (k : ℕ) (r : ZMod p) (z : ℂ) : Prop :=
  ∃ n : Level p k → ℤ, amplitude n = z ∧ ∀ t, reduce p k t ≠ r → n t = 0

theorem Localized.sub {r : ZMod p} {x y : ℂ} (hx : Localized k r x)
    (hy : Localized k r y) : Localized k r (x-y) := by
  obtain ⟨n,rfl,hn⟩ := hx
  obtain ⟨m,rfl,hm⟩ := hy
  refine ⟨n-m,amplitude_sub _ _,fun t ht => ?_⟩
  rw [Pi.sub_apply,hn t ht,hm t ht,sub_zero]

theorem Localized.disjoint {r s : ZMod p} {x : ℂ} (hx : Localized k r x)
    (hy : Localized k s x) (hne : r ≠ s) : x = 0 := by
  obtain ⟨n,rfl,hn⟩ := hx
  obtain ⟨m,he,hm⟩ := hy
  have hz : amplitude (n-m) = 0 := by rw [amplitude_sub,he,sub_self]
  apply invariant_vanishes (stride_ne p k)
  intro t
  have h : reduce p k (t+stride p k) = reduce p k t := by simp
  by_cases ht : reduce p k t = r
  · have e := zero_shift _ hz t
    simpa only [Pi.sub_apply,hm _ (show reduce p k (t+stride p k) ≠ s by rw [h,ht]; exact hne),
      hm _ (show reduce p k t ≠ s by rw [ht]; exact hne),sub_zero] using e
  · rw [hn t ht,hn _ (by rw [h];exact ht)]

def correlate (n m : Level p k → ℤ) (w : Level p k) := ∑ y, n (w+y) * m y

theorem correlation (n m : Level p k → ℤ) :
    amplitude (correlate n m) = amplitude n * conj (amplitude m) := by
  unfold amplitude correlate
  simp only [Int.cast_sum,Int.cast_mul,sum_mul,map_sum,map_mul,map_intCast,
    ← AddChar.map_neg_eq_conj]
  rw [sum_comm,← Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  rw [Finset.sum_mul]
  apply Fintype.sum_equiv (Equiv.addRight y)
  intro w
  change _ = (n (w+y) : ℂ)*ZMod.stdAddChar (w+y)*((m y:ℂ)*ZMod.stdAddChar (-y))
  rw [AddChar.map_add_eq_mul]
  have h : ZMod.stdAddChar y * ZMod.stdAddChar (-y) = 1 := by
    rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
  linear_combination -(n (w+y):ℂ)*(m y:ℂ)*ZMod.stdAddChar w*h

theorem Localized.cross {r s : ZMod p} {x y : ℂ} (hx : Localized k r x)
    (hy : Localized k s y) : Localized k (r-s) (x*conj y) := by
  obtain ⟨n,rfl,hn⟩ := hx
  obtain ⟨m,rfl,hm⟩ := hy
  refine ⟨correlate n m,correlation _ _,?_⟩
  intro w hw
  apply sum_eq_zero
  intro t _
  by_cases ht : reduce p k t = s
  · rw [hn _ (by rw [map_add,ht];exact mt (fun h => eq_sub_of_add_eq h) hw),zero_mul]
  · rw [hm t ht,mul_zero]

theorem translated_amplitude (n m : Level p k → ℤ) (v : Level p k)
    (he : ∀ t, m (t+v) = n t) : amplitude m = amplitude n * ZMod.stdAddChar v := by
  symm
  rw [amplitude,amplitude,Finset.sum_mul]
  apply Fintype.sum_equiv (Equiv.addRight v)
  intro t
  change _ = (m (t+v) : ℂ)*ZMod.stdAddChar (t+v)
  rw [he,AddChar.map_add_eq_mul,mul_assoc]

end CubicLifts
