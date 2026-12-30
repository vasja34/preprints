import Splitting.Boundaries
namespace Splitting.Actions.Witness
open ActionLaw
variable {p a u K r t : Int} {b j : Nat}

def SameSide (p a u : Int) := ∃ z : Int, p ∣ u-a*z*z
/-- Explicit residue hypothesis used ONLY to cross between arbitrary representatives.
    The profile counts in SpectrumXV use no such hypothesis. -/
def FourthCover (p : Int) := ∀ z : Int, ¬ p ∣ z → ∃ v : Int, p ∣ z*z-v*v*v*v

theorem cover_three : FourthCover 3 := by
  intro z unit
  exact ⟨1,by have := fork_unit_square z unit; simp; omega⟩

theorem cover_seven : FourthCover 7 := by
  intro z unit
  have e : z%7=1 ∨ z%7=2 ∨ z%7=3 ∨ z%7=4 ∨ z%7=5 ∨ z%7=6 := by omega
  rcases e with k|k|k|k|k|k
  · exact ⟨1,by rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod z z,k];decide⟩
  · exact ⟨3,by rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod z z,k];decide⟩
  · exact ⟨2,by rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod z z,k];decide⟩
  · exact ⟨2,by rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod z z,k];decide⟩
  · exact ⟨3,by rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod z z,k];decide⟩
  · exact ⟨1,by rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod z z,k];decide⟩

theorem remove_pairs (pr : PrimeBlock p) (ha : ¬ p ∣ a) (hb : 0 < b)
    (c : Cert p a (b+j) (K*(p^j*p^j))) : Cert p a b K := by
  induction j with
  | zero => simpa using c
  | succ j ih =>
    rw [show K*(p^(j+1)*p^(j+1))=p*(p*(K*(p^j*p^j))) by rw [Int.pow_succ];grind] at c
    exact ih (peel pr ha (by omega) c)

theorem depth_test (pr : PrimeBlock p) (ha : ¬ p ∣ a) (ht : ¬ p ∣ t)
    (b j : Nat) :
    Holds p a b (root ((p^j*t)*(p^j*t)) (n:=1) 0) ↔ b ≤ j := by
  have nz : t ≠ 0 := fun e => ht (by rw [e];simp)
  have pos : 0 < p^j*t*(p^j*t) := by
    have : p^j*t ≠ 0 := Int.mul_ne_zero (Int.pow_ne_zero pr.nz) nz
    rcases Int.lt_or_gt_of_ne this with l|g
    · exact Int.mul_pos_of_neg_of_neg l l
    · exact Int.mul_pos g g
  rw [one_root p _ _ pos]
  constructor
  · intro H
    by_cases c : b ≤ j
    · exact c
    have d := weaker (show 1+j ≤ b by omega) (cert pr pos H)
    rw [show p^j*t*(p^j*t)=t*t*(p^j*p^j) by grind] at d
    exact False.elim (pr.mul ht ht (lead_zero (remove_pairs pr ha (by decide) d)))
  intro le
  refine ⟨⟨0,-(p^j*t),p^j*t,0⟩,shallow le ?_,?_⟩
  · exact ⟨by simp,⟨-t+p*a*t,by grind⟩⟩
  · simp [ForkSquare,sixMul];grind

theorem same_root (pr : PrimeBlock p) (fc : FourthCover p) (hu : ¬ p ∣ u)
    (e : SameSide p a u) (b : Nat) (n : Int) : Has p a b (p*u*(n*n)) := by
  obtain ⟨z,k,hk⟩ := e
  have unit : ¬ p ∣ z := by
    rintro ⟨w,hw⟩
    exact hu ⟨k+a*w*z,by grind⟩
  obtain ⟨v,l,hl⟩ := fc z unit
  have e0 : p ∣ v*v*v*v*a + (-u) := ⟨-k-a*l,by grind⟩
  have uv : ¬ p ∣ v*v*v*v*a := by
    intro H
    apply hu
    simpa only [show v*v*v*v*a - (v*v*v*v*a + -u)=u by omega] using Int.dvd_sub H e0
  obtain ⟨d,_,hd⟩ := fourth pr uv e0 b
  let s := d*v
  have hs : p^b ∣ s*s*s*s*a-u := by
    rw [show s*s*s*s*a-u=d*d*d*d*(v*v*v*v*a)+ -u by unfold s;grind]
    exact Int.dvd_trans (power_le p (Nat.le_succ b)) hd
  by_cases z0 : b = 0
  · subst b
    exact ⟨⟨0,-(p*u*n),n,0⟩,by simp [World],by simp [ForkSquare,sixMul];grind⟩
  have us : ¬ p ∣ s := by
    intro bad
    apply hu
    have d1 : p ∣ s*s*s*s*a := by
      obtain ⟨w,hw⟩ := bad
      exact ⟨w*s*s*s*a,by grind⟩
    simpa only [show s*s*s*s*a-(s*s*s*s*a-u)=u by omega] using Int.dvd_sub d1 (Int.dvd_trans (first_digit p (by omega)) hs)
  obtain ⟨r,k',eq⟩ := pr.inv us b
  have rs : p^b ∣ r*s-1 := ⟨-k',by grind⟩
  let M : SixMatrix := ⟨0,-(p*u*n),n,0⟩
  let D := forkLift r s
  have det : forkDet D = 1 := fork_lift_det r s
  refine ⟨forkConj D M,lift_diagonal M rs ?_,?_⟩
  · constructor
    · simp [M,forkConj,forkDiag,sixMul,forkAdj]
    · obtain ⟨q,hq⟩ := hs
      refine ⟨p*n*(r*r*q+k'*(r*s+1)*s*s*a),?_⟩
      simp only [M,forkConj,forkDiag,sixMul,forkAdj]
      have combined : -r*r*u+a*s*s =
          p^b*(r*r*q+k'*(r*s+1)*s*s*a) := by
        calc
          _ = r*r*(s*s*s*s*a-u)+(1-r*s)*(r*s+1)*s*s*a := by grind
          _ = _ := by rw [hq,show 1-r*s=p^b*k' by omega];grind
      calc
        _ = p*n*(-r*r*u+a*s*s) := by clear hq hk hl hd eq combined; grind
        _ = _ := by rw [combined];ac_rfl
  · unfold ForkSquare
    rw [← fork_conj_mul _ det,show sixMul M M = forkScalar (-(p*u*(n*n))) by
      simp [M,sixMul,forkScalar];grind,fork_conj_scalar _ det]
    rfl

theorem side_test (pr : PrimeBlock p) (fc : FourthCover p) (ha : ¬ p ∣ a)
    (hu : ¬ p ∣ u) (pos : 0 < u) (ht : ¬ p ∣ t) (b j : Nat) :
    Holds p a b (root (p*u*((p^j*t)*(p^j*t))) (n:=1) 0) ↔
      b ≤ j+1 ∨ SameSide p a u := by
  have nz : t ≠ 0 := fun e => ht (by rw [e];simp)
  have sq : 0 < p^j*t*(p^j*t) := by
    have : p^j*t ≠ 0 := Int.mul_ne_zero (Int.pow_ne_zero pr.nz) nz
    rcases Int.lt_or_gt_of_ne this with l|g
    · exact Int.mul_pos_of_neg_of_neg l l
    · exact Int.mul_pos g g
  have hp := Int.mul_pos (Int.mul_pos (show 0 < p by have := pr.large;omega) pos) sq
  rw [one_root p _ _ hp]
  constructor
  · intro H
    by_cases c : b ≤ j+1
    · exact Or.inl c
    have d := weaker (show 2+j ≤ b by omega) (cert pr hp H)
    rw [show p*u*(p^j*t*(p^j*t))=p*(u*t*t)*(p^j*p^j) by grind] at d
    obtain ⟨z,k,hk⟩ := lead_one pr (remove_pairs pr ha (by decide) d)
    obtain ⟨v,w,hw⟩ := pr.inverse _ ht
    right
    refine ⟨z*v, v*v*k+u*w*(1+v*t),?_⟩
    calc
      _ = (u*t*t-a*z*z)*v*v+u*(1-v*t)*(1+v*t) := by grind
      _ = _ := by rw [hk,show 1-v*t=p*w by omega];grind
  rintro (le|side)
  · let n := p^j*t
    refine ⟨⟨0,-(p*u*n),n,0⟩,shallow le ?_,?_⟩
    · exact ⟨by simp,⟨(a-u)*t,by rw [Int.pow_succ];unfold n;grind⟩⟩
    · simp only [ForkSquare,sixMul,SixMatrix.mk.injEq,n];grind
  · exact same_root pr fc hu side b _
end Splitting.Actions.Witness
