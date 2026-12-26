module
public import Calibration.Schedule
@[expose] public section
noncomputable section
namespace Calibration

def grid (a : ℝ) (q : ℕ) (x : ℝ) : Prop :=
  x = 1 ∨ ∃ j < q, x = node a j

theorem residue {p : ℤ} {q : ℕ} (hq : 0 < q) (hc : IsCoprime p (q:ℤ)) (i : ℕ) :
    ∃ j < q, ∃ m : ℤ, (j:ℤ)*p = m*q + i := by
  obtain ⟨u,v,h⟩ := hc
  let z := u*i
  have hp : 0 < (q:ℤ) := by exact_mod_cast hq
  have hl := Int.emod_nonneg z hp.ne'
  have hr := Int.emod_lt_of_pos z hp
  refine ⟨(z%q).toNat, by omega, -(v*i+p*(z/q)), ?_⟩
  rw [Int.toNat_of_nonneg hl, eq_sub_of_add_eq (Int.emod_add_mul_ediv z q)]
  unfold z
  linear_combination i*h

theorem landing {p : ℤ} {q : ℕ} {a H : ℝ} (hq : 0 < q)
    (hc : IsCoprime p (q:ℤ)) (hm : H ≤ 1) (hd : q * |q*a-p| ≤ H)
    (i : ℕ) (hi : i ≤ q) :
    ∃ x, grid a q x ∧ |q*x-i| ≤ H := by
  have hQ : (0:ℝ) < q := by exact_mod_cast hq
  have hH := (mul_nonneg hQ.le (abs_nonneg _)).trans hd
  by_cases ht : i = q
  · subst i
    exact ⟨1,Or.inl rfl, by simpa⟩
  by_cases hz : i = 0
  · subst i
    exact ⟨0,Or.inr ⟨0,hq,by simp [node]⟩,by simpa⟩
  obtain ⟨j,hj,m,h⟩ := residue hq hc i
  have hh : (j:ℝ)*p = m*q + i := by exact_mod_cast h
  have he : (q:ℝ)*(j*a-m)-i = j*(q*a-p) := by linarith
  have hj' : (j:ℝ) < q := by exact_mod_cast hj
  have hs : |(q:ℝ)*(j*a-m)-i| ≤ H ∧ |(q:ℝ)*(j*a-m)-i| < 1 := by
    rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg j)]
    refine ⟨(mul_le_mul_of_nonneg_right hj'.le (abs_nonneg _)).trans hd, ?_⟩
    rcases (abs_nonneg ((q:ℝ)*a-p)).eq_or_lt with h0|h0
    · rw [← h0,mul_zero]; norm_num
    · exact (mul_lt_mul_of_pos_right hj' h0).trans_le (hd.trans hm)
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have h2 : (i:ℝ)+1 ≤ q := by exact_mod_cast Nat.lt_of_le_of_ne hi ht
  have h3 := abs_lt.mp hs.2
  refine ⟨j*a-m, Or.inr ⟨j,hj,?_⟩,hs.1⟩
  have hb : 0 ≤ (j:ℝ)*a-m ∧ (j:ℝ)*a-m < 1 := by
    constructor
    · apply le_of_mul_le_mul_left _ hQ; linarith
    · apply lt_of_mul_lt_mul_left _ hQ.le; linarith
  exact (Int.fract_eq_self.mpr hb).symm.trans (Int.fract_sub_intCast _ _)

theorem bracket {p : ℤ} {q : ℕ} {a H t : ℝ} (hq : 0 < q)
    (hc : IsCoprime p (q:ℤ)) (hm : H ≤ 1) (hd : q * |q*a-p| ≤ H)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ x y, grid a q x ∧ grid a q y ∧ x ≤ t ∧ t ≤ y ∧ y-x ≤ (1+2*H)/q := by
  classical
  have hQ : (0:ℝ) < q := by exact_mod_cast hq
  have hH := (mul_nonneg hQ.le (abs_nonneg _)).trans hd
  let P := fun i : ℕ => ∃ x, grid a q x ∧ |q*x-i| ≤ H ∧ t ≤ x
  have he : P q := ⟨1,Or.inl rfl,by simpa,ht.2⟩
  have ex : ∃ i, P i := ⟨q,he⟩
  have hq' := Nat.find_min' ex he
  obtain ⟨y,hy,hy',hty⟩ := Nat.find_spec ex
  have hyr := (abs_le.mp hy').2
  by_cases h : Nat.find ex = 0
  · rw [h,Nat.cast_zero] at hyr
    refine ⟨0,y,Or.inr ⟨0,hq,by simp [node]⟩,hy,ht.1,hty,?_⟩
    rw [le_div_iff₀ hQ]
    linarith
  let i := Nat.find ex - 1
  have hx' : i < Nat.find ex := by omega
  obtain ⟨x,hx,he'⟩ := landing hq hc hm hd i (hx'.le.trans hq')
  have hxt : x ≤ t := le_of_not_gt fun h' => Nat.find_min ex hx' ⟨x,hx,he',h'.le⟩
  refine ⟨x,y,hx,hy,hxt,hty,?_⟩
  rw [le_div_iff₀ hQ]
  have hi : (Nat.find ex:ℝ) = i+1 := by exact_mod_cast (show Nat.find ex = i+1 by omega)
  linarith [(abs_le.mp he').1]

theorem schedule_bound {p : ℤ} {q K N : ℕ} {a e H : ℝ} (ha : 1 < a)
    (hk : a ≤ (K:ℝ)) (he : 0 ≤ e) (hq : 0 < q) (hc : IsCoprime p (q:ℤ))
    (hm : H ≤ 1) (hd : q * |q*a-p| ≤ H) (hn : 1 + (K+1)*(q-1) ≤ N) :
    cert a N e (((K:ℝ)+1)*q*e + (1+2*H)/q) := by
  let A := fun _ : ℝ → ℝ => walk a (q-1)
  refine ⟨A,⟨fun _ _ _ _ => rfl,fun _ => ⟨(walk_length hk _).trans hn,walk_legal ha _⟩⟩,?_⟩
  intro C hC hp t ht
  obtain ⟨h1,hj⟩ := walk_error ha hk he _ hp
  have hv : ∀ x, grid a q x → |defect C x| ≤ ((K:ℝ)+1)*q*e := by
    rintro x (rfl|⟨j,hj',rfl⟩)
    · have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
      apply h1.trans
      nth_rw 1 [← one_mul e]
      exact mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (by simp) hq1) he
    · apply (hj _ (by omega : j ≤ q-1)).trans
      gcongr
  obtain ⟨x,y,hx,hy,hxt,hty,hgap⟩ := bracket hq hc hm hd ht
  have hl := (abs_le.mp (hv _ hx)).1
  have hr := (abs_le.mp (hv _ hy)).2
  unfold defect at *
  rw [abs_le]
  constructor <;> linarith [hC hxt,hC hty]

end Calibration
