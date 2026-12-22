module

public import CubicLifts.Lifting

/-! A third reduced point repairs a pair containing an inflection. -/

@[expose] public section
namespace CubicLifts

variable {K : Type} [Field K]

def slopeEquation (c d : K × K) (x : K) :=
  d.2^2 * (3*x^2+c.1)^2 - 4*d.1^2 * (x^3 + c.1*x + c.2)

def residual (c : K × K) (r x : K) := 3*x^2+2*r*x+2*c.1+r^2

theorem slope_contact {c d P : K × K} (h : contact c d P) :
    slopeEquation c d P.1 = 0 := by
  obtain ⟨hf,hj⟩ := h
  unfold cubic at hf
  unfold jet at hj
  unfold slopeEquation
  linear_combination (d.2*(3*P.1^2+c.1)-2*d.1*P.2) * hj - 4*d.1^2 * hf

theorem slope_point {c d : K × K} {x : K} (h₂ : (2:K) ≠ 0) (hu : d.1 ≠ 0)
    (h : slopeEquation c d x = 0) : ∃ y, contact c d (x,y) := by
  let y := -(d.2*(3*x^2+c.1))/(2*d.1)
  have hj : jet c d (x,y) = 0 := by
    simp only [jet,y]; field_simp; ring
  refine ⟨y,?_,hj⟩
  simp only [cubic]
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero h₂ hu))
  unfold slopeEquation at h
  simp only [jet] at hj
  linear_combination (d.2*(3*x^2+c.1)-2*d.1*y)*hj - h

theorem flex_factor {c d P : K × K} (hP : contact c d P) (hf : bend d P = 0) (x : K) :
    slopeEquation c d x = 3*d.2^2*(x-P.1)^2*residual c P.1 x := by
  have h := slope_contact hP
  unfold bend at hf
  unfold slopeEquation at h ⊢
  unfold residual
  linear_combination h + 4*(x^3-P.1^3+c.1*(x-P.1))*hf

theorem nonzero_gradient {c d P : K × K} (h₂ : (2:K) ≠ 0)
    (hs : smooth c) (hu : d.1 ≠ 0) (hP : contact c d P) :
    3*P.1^2 + c.1 ≠ 0 := by
  intro h
  have hj := hP.2
  unfold jet at hj
  rw [h,mul_zero,zero_add] at hj
  exact no_singularity hs hP.1 ((mul_eq_zero.mp hj).resolve_left (mul_ne_zero h₂ hu)) h

theorem repair_flex {c d P Q : K × K} (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0)
    (hs : smooth c) (hd : primitive d)
    (hP : contact c d P) (hQ : contact c d Q) (hne : P.1 ≠ Q.1)
    (hf : bend d P = 0) : ∃ S, ordinary c d Q ∧ ordinary c d S ∧ Q.1 ≠ S.1 := by
  have h := hf
  unfold bend at h
  have hv : d.2 ≠ 0 := by
    intro h₀
    have hu := hd.elim IsUnit.ne_zero (fun h' => (h'.ne_zero h₀).elim)
    simp [h₀,hu] at h
  have hv' := mul_ne_zero h₃ (pow_ne_zero 2 hv)
  have hu : d.1 ≠ 0 := by
    intro h₀
    rw [h₀,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at h
    have hr := (mul_eq_zero.mp h).resolve_left hv'
    have deriv (Z : K × K) (hz : contact c d Z) : 3 * Z.1 ^ 2 + c.1 = 0 := by
      have h' := hz.2
      unfold jet at h'
      rw [h₀,mul_zero,zero_mul,add_zero] at h'
      exact (mul_eq_zero.mp h').resolve_left hv
    have ha := deriv P hP
    simp [hr] at ha
    have hb := deriv Q hQ
    simp [ha,h₃] at hb
    exact hne (hr.trans hb.symm)
  have hq := slope_contact hQ
  rw [flex_factor hP hf] at hq
  have hq' := (mul_eq_zero.mp hq).resolve_left
    (mul_ne_zero hv' (pow_ne_zero 2 (sub_ne_zero.mpr hne.symm)))
  let x := -(2*P.1+3*Q.1)/3
  have hx : 3*x + 2*P.1 + 3*Q.1 = 0 := by unfold x; field_simp; ring
  have hr : residual c P.1 x = 0 := by
    unfold residual at hq' ⊢
    linear_combination hq' + (x-Q.1)*hx
  have hxr : x ≠ P.1 := by
    intro he
    rw [he] at hr
    apply mul_ne_zero h₂ (nonzero_gradient h₂ hs hu hP)
    unfold residual at hr
    linear_combination hr
  have hxs : Q.1 ≠ x := by
    intro he
    rw [← he] at hx
    have ht : P.1+3*Q.1 = 0 := by apply mul_left_cancel₀ h₂; linear_combination hx
    apply mul_ne_zero h₂ (nonzero_gradient h₂ hs hu hQ)
    unfold residual at hq'
    linear_combination hq' - (P.1-Q.1)*ht
  have ho (Z : K × K) (hz : Z.1 ≠ P.1) : bend d Z ≠ 0 := by
    intro hb
    apply mul_ne_zero hv' (sub_ne_zero.mpr hz)
    unfold bend at hb
    linear_combination hb - h
  obtain ⟨y,hy⟩ := slope_point (c := c) (x := x) h₂ hu (by
    rw [flex_factor hP hf,hr,mul_zero])
  exact ⟨(x,y), ⟨hQ,ho Q hne.symm⟩, ⟨hy,ho (x,y) hxr⟩,hxs⟩

theorem two_ordinary {c d : K × K} (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0)
    (hs : smooth c) (hd : primitive d) (hm : twoMarks c d) :
    ∃ P Q, ordinary c d P ∧ ordinary c d Q ∧ P.1 ≠ Q.1 := by
  obtain ⟨P,Q,hP,hQ,hne⟩ := hm
  by_cases hf : bend d P = 0
  · exact ⟨Q,repair_flex h₂ h₃ hs hd hP hQ hne hf⟩
  by_cases hg : bend d Q = 0
  · exact ⟨P,repair_flex h₂ h₃ hs hd hQ hP hne.symm hg⟩
  exact ⟨P,Q,⟨hP,hf⟩,⟨hQ,hg⟩,hne⟩

end CubicLifts
