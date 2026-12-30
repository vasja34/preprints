import Splitting.Coverage
namespace Splitting.Actions.Witness
open ActionLaw
variable {p a u K : Int} {b j : Nat}

def Has (p a : Int) (b : Nat) (K : Int) : Prop :=
  ∃ A, World p a b A ∧ ForkSquare K A

def Cert (p a : Int) (b : Nat) (K : Int) : Prop :=
  ∃ x y z : Int, p^b ∣ x ∧ p^b ∣ y+p*a*z ∧ x*x+y*z= -K

theorem cert (pr : PrimeBlock p) (pos : 0 < K) (q : Has p a b K) :
    Cert p a b K := by
  obtain ⟨A,hA,rootA⟩ := q
  obtain ⟨hw,hd⟩ := fork_square_trace _ pos A rootA
  have l := hA.1
  rw [show A.x - A.w = 2*A.x by omega] at l
  exact ⟨A.x,A.y,A.z,pr.strip pr.two l,hA.2,hd⟩

theorem lead_zero (c : Cert p a 1 K) : p ∣ K := by
  unfold Cert at c
  rw [Int.pow_one] at c
  obtain ⟨x,y,z,⟨r,hr⟩,⟨s,hs⟩,hk⟩ := c
  exact ⟨-r*x-(s-a*z)*z, by grind⟩

theorem lead_one (pr : PrimeBlock p) (c : Cert p a 2 (p*u)) :
    ∃ z : Int, p ∣ u-a*z*z := by
  obtain ⟨x,y,z,⟨r,hr⟩,⟨s,hs⟩,hk⟩ := c
  rw [show p^2=p*p by rw [Int.pow_succ,Int.pow_one]] at hr hs
  refine ⟨z, -(r*x+s*z), ?_⟩
  apply Int.eq_of_mul_eq_mul_left pr.nz
  grind

theorem weaker (le : j ≤ b) (c : Cert p a b K) : Cert p a j K := by
  obtain ⟨x,y,z,hx,hy,hk⟩ := c
  exact ⟨x,y,z,Int.dvd_trans (power_le _ le) hx,Int.dvd_trans (power_le _ le) hy,hk⟩

theorem peel (pr : PrimeBlock p) (ha : ¬ p ∣ a) (hb : 0 < b)
    (c : Cert p a (b+1) (p*(p*K))) : Cert p a b K := by
  obtain ⟨x,y,z,hx,hy,hk⟩ := c
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  obtain ⟨l,hl⟩ := first_digit p hb
  rw [Int.pow_succ'] at hr hs
  have dz : p ∣ z := by
    by_cases hz : p ∣ z
    · exact hz
    apply False.elim
    apply pr.mul (pr.mul ha hz) hz
    let x' := p^b*r
    have hmul : p*(a*z*z) = p*(p*(K+s*l*z+x' * x')) := by
      rw [show x=p*x' by unfold x'; grind] at hk
      grind
    exact ⟨K+s*l*z+x'*x',Int.eq_of_mul_eq_mul_left pr.nz hmul⟩
  obtain ⟨z',ez⟩ := dz
  let X := p^b*r
  let Y := p^b*s-a*z
  refine ⟨X,Y,z',⟨r,rfl⟩,⟨s,by unfold Y; grind⟩,?_⟩
  have ex : x=p*X := by unfold X;grind
  have ey : y=p*Y := by unfold Y;grind
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero pr.nz pr.nz)
  rw [ex,ey,ez] at hk
  grind

end Splitting.Actions.Witness
