import Splitting.SquareRange
namespace Splitting.Actions.Witness
variable {p a u K : Int} {b j : Nat}

def evenM (p : Int) (j : Nat) := p^j * p^j
def oddM (p u : Int) (j : Nat) := p*u*(p^j * p^j)

theorem even_pos (pr : PrimeBlock p) (j : Nat) : 0 < evenM p j := by
  have := pr.large
  exact Int.mul_pos (Int.pow_pos (by omega)) (Int.pow_pos (by omega))

theorem odd_pos (pr : PrimeBlock p) (hu : 0 < u) (j : Nat) : 0 < oddM p u j := by
  have := pr.large
  exact Int.mul_pos (Int.mul_pos (by omega) hu) (even_pos pr j)

theorem even_miss (pr : PrimeBlock p) (ha : ¬ p ∣ a) (j : Nat) :
    ¬ Cert p a (j+1) (evenM p j) := by
  induction j with
  | zero =>
    intro hc
    apply pr.not_one
    simpa only [evenM,Int.pow_zero,Int.one_mul] using lead_zero hc
  | succ j ih =>
    intro hc
    apply ih
    rw [show evenM p (j+1)=p*(p*evenM p j) by unfold evenM;rw [Int.pow_succ]; grind] at hc
    exact peel pr ha (by omega) hc

theorem odd_miss (pr : PrimeBlock p) (ha : ¬ p ∣ a)
    (miss : ∀ z : Int, ¬ p ∣ u-a*z*z) (j : Nat) :
    ¬ Cert p a (j+2) (oddM p u j) := by
  induction j with
  | zero =>
    intro hc
    simp only [oddM,Int.pow_zero,Int.mul_one] at hc
    obtain ⟨z,hz⟩ := lead_one pr hc
    exact miss z hz
  | succ j ih =>
    intro hc
    apply ih
    rw [show oddM p u (j+1)=p*(p*oddM p u j) by unfold oddM;rw [Int.pow_succ];grind] at hc
    exact peel pr ha (by omega) hc

theorem diagonal (pr : PrimeBlock p) (ha : ¬ p ∣ a) (b j : Nat) :
    Has p a b (evenM p j) ↔ b ≤ j := by
  constructor
  · intro H
    by_cases l : b ≤ j
    · exact l
    exact False.elim (even_miss pr ha j (weaker (by omega) (cert pr (even_pos pr j) H)))
  intro l
  refine ⟨⟨0,-(p^j),p^j,0⟩,shallow l ?_,?_⟩
  · simp only [World]
    exact ⟨by simp,⟨p*a-1,by grind⟩⟩
  · simp only [ForkSquare,sixMul,SixMatrix.mk.injEq,evenM]
    grind

theorem odd_hit (p u : Int) (b j : Nat) : Has p u b (oddM p u j) := by
  refine ⟨⟨0,-(p*u*p^j),p^j,0⟩,?_,?_⟩
  · simp only [World]
    exact ⟨by simp,⟨0,by grind⟩⟩
  · simp only [ForkSquare,sixMul,SixMatrix.mk.injEq,oddM]
    grind

theorem off_diagonal (pr : PrimeBlock p) (ha : ¬ p ∣ a) (hu : 0 < u)
    (miss : ∀ z : Int, ¬ p ∣ u-a*z*z) (b j : Nat) :
    Has p a b (oddM p u j) ↔ b ≤ j+1 := by
  constructor
  · intro H
    by_cases l : b ≤ j+1
    · exact l
    exact False.elim (odd_miss pr ha miss j
      (weaker (by omega) (cert pr (odd_pos pr hu j) H)))
  intro l
  refine ⟨⟨0,-(p*u*p^j),p^j,0⟩,shallow l ?_,?_⟩
  · simp only [World]
    exact ⟨by simp,⟨a-u,by rw [Int.pow_succ];grind⟩⟩
  · simp only [ForkSquare,sixMul,SixMatrix.mk.injEq,oddM]
    grind

open ActionLaw
theorem one_root (p a : Int) (b : Nat) (hK : 0 < K) :
    Holds p a b (root K (n:=1) 0) ↔ Has p a b K := by
  constructor
  · rintro ⟨v,hv,hq⟩
    exact ⟨v 0,hv 0,(root_iff K hK v 0).mp hq⟩
  · rintro ⟨A,hA,q⟩
    exact ⟨fun _ => A,fun _ => hA,(root_iff K hK _ 0).mpr q⟩
end Splitting.Actions.Witness
