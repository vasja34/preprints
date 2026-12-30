import Splitting.Block

namespace Splitting.Actions.Witness
variable {p a x y : Int} {b h : Nat}

/-- A fourfold power lift of the *fixed* initial solution 1.
    At each step only an ordinary modular inverse is used. -/
theorem fourth (pr : PrimeBlock p) (hx : ¬ p ∣ x) (first : p ∣ x+y)
    (n : Nat) : ∃ r : Int, p ∣ r-1 ∧ p^(n+1) ∣ r*r*r*r*x + y := by
  induction n with
  | zero => exact ⟨1, by simp, by change p^1 ∣ _; rw [Int.pow_one]; simpa using first⟩
  | succ n ih =>
    obtain ⟨r, hr, d, hd⟩ := ih
    have ru : ¬ p ∣ r := by
      intro e
      apply pr.not_one
      simpa only [show r-(r-1)=1 by omega] using Int.dvd_sub e hr
    have un : ¬ p ∣ 4*r*r*r*x := by
      have four : ¬ p ∣ 4 := pr.mul pr.two pr.two
      exact pr.mul (pr.mul (pr.mul (pr.mul four ru) ru) ru) hx
    obtain ⟨t,k,hk⟩ := pr.solve un d 1
    rw [Int.pow_one] at hk
    let m := p^(n+1)
    have pm : p ∣ m := first_digit _ (by omega)
    refine ⟨r+m*t, ?_, ?_⟩
    · rw [show r+m*t-1=r-1+m*t by grind]
      exact Int.dvd_add hr (Int.dvd_mul_of_dvd_left pm)
    rw [Int.pow_succ p (n+1)]
    let w := 6*r*r+4*r*m*t+m*m*t*t
    have e : (r+m*t)*(r+m*t)*(r+m*t)*(r+m*t)*x+y =
        m*(d+4*r*r*r*x*t)+m*(m*(t*t*x*w)) := by
      change r*r*r*r*x+y=m*d at hd
      unfold w
      grind
    rw [e,hk]
    exact Int.dvd_add (by rw [← Int.mul_assoc];exact Int.dvd_mul_right ..)
      (Int.mul_dvd_mul_left m (Int.dvd_mul_of_dvd_left pm))

theorem align (pr : PrimeBlock p) (ha : ¬ p ∣ a) {A : SixMatrix}
    (w : World p a 2 A) (hz : ¬ p ∣ A.z) (h : Nat) :
    ∃ P, forkDet P = 1 ∧ World p a h (forkConj P A) := by
  obtain ⟨k,hk⟩ := w.1
  obtain ⟨l,hl⟩ := w.2
  rw [show p^2=p*p by rw [Int.pow_succ,Int.pow_one]] at hk hl
  obtain ⟨q,hq⟩ := pr.solve (pr.mul pr.two hz) k h
  let B := forkConj (forkShear (p*p*q)) A
  have bg : p^h ∣ B.x - B.w := by
    rw [show B.x-B.w = p*p*(k+2*A.z*q) by
      simp only [B,forkConj,forkShear,sixMul,forkAdj]; grind]
    exact Int.dvd_mul_of_dvd_right hq
  have bz : B.z = A.z := by simp [B,forkConj,forkShear,sixMul,forkAdj]
  have byy : p*p ∣ B.y + p*a*B.z := by
    refine ⟨l-q*(A.x-A.w)-p*p*q*q*A.z,?_⟩
    simp only [B,forkConj,forkShear,sixMul,forkAdj]
    grind
  obtain ⟨m,hm⟩ := byy
  let Y := p*m - a*B.z
  have ye : B.y=p*Y := by unfold Y; grind
  have yu : ¬ p ∣ Y := by
    intro hy
    apply pr.mul ha (bz.symm ▸ hz : ¬ p ∣ B.z)
    have hh := Int.dvd_sub (Int.dvd_mul_right p m) hy
    rwa [show p*m-Y=a*B.z by unfold Y; grind] at hh
  have first : p ∣ Y + a*B.z := ⟨m,by unfold Y; grind⟩
  obtain ⟨r,hr,hr4⟩ := fourth pr yu first h
  have ru : ¬ p ∣ r := by
    intro e
    apply pr.not_one
    simpa only [show r-(r-1)=1 by omega] using Int.dvd_sub e hr
  obtain ⟨s,k',hs⟩ := pr.inv ru h
  have e : p^h ∣ r*s-1 := ⟨-k',by grind⟩
  let D := forkLift r s
  refine ⟨sixMul D (forkShear (p*p*q)),?_,?_⟩
  · rw [fork_det_mul, show forkDet D = 1 from fork_lift_det r s]; simp [forkDet, forkShear]
  rw [fork_conj_product]
  apply lift_diagonal B e
  constructor
  · rw [show (forkConj (forkDiag r s) B).x - (forkConj (forkDiag r s) B).w =
        (r*s)*(B.x-B.w) by simp only [forkConj, forkDiag, forkAdj, sixMul]; grind]
    exact Int.dvd_mul_of_dvd_right bg
  · have er := Int.dvd_trans (power_le p (Nat.le_succ h)) hr4
    have ec := Int.dvd_mul_of_dvd_left (c:=((r*s+1)*a*B.z)) e
    have et := Int.dvd_mul_of_dvd_right (b:=p) (Int.dvd_add er ec)
    apply pr.strip (pr.mul ru ru)
    simp only [forkConj, forkDiag, forkAdj, sixMul]
    obtain ⟨j,hj⟩ := et
    refine ⟨j, ?_⟩
    rw [← hj,ye]
    clear pr ha w hz hk hl hq bg bz hm ye yu first hr hr4 ru hs e er ec hj
    grind
end Splitting.Actions.Witness
