import Splitting.Motion
namespace Splitting.Actions.Witness
variable {p a u : Int} {b h n : Nat}

theorem scalar_step (p w : Int) {A : SixMatrix} (ok : World p a h A) :
    World p a (h+1) (forkLinear p w A (forkScalar 1)) := by
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := ok
  simp only [World, forkLinear, forkScalar, Int.pow_succ]
  exact ⟨⟨r,by grind⟩,⟨s,by grind⟩⟩

/-- One source element at a time. No choice is made uniformly over elements. -/
theorem move_one (pr : PrimeBlock p) (ha : ¬ p ∣ a) (u : Int)
    (pos : 0 < b) (le : b ≤ h) {A : SixMatrix} (w : World p a b A) :
    World p u b A ∨ ∃ P, forkDet P = 1 ∧ World p a h (forkConj P A) := by
  induction b generalizing h A with
  | zero => omega
  | succ b ih =>
    by_cases low : b = 0
    · subst b; exact .inl (one_transfer u w)
    by_cases hz : p ∣ A.z
    · obtain ⟨z,hz⟩ := hz
      obtain ⟨r,hr⟩ := w.1
      obtain ⟨s,hs⟩ := w.2
      rw [Int.pow_succ] at hr hs
      let B : SixMatrix := ⟨p^b*r,p^b*s-p*a*z,z,0⟩
      have v : World p a b B := by
        simp only [World, B]
        exact ⟨⟨r,by grind⟩,⟨s,by grind⟩⟩
      have e : A = forkLinear p A.w B (forkScalar 1) := by
        cases A
        simp only [B, forkLinear, forkScalar, SixMatrix.mk.injEq] at *
        grind
      cases h with
      | zero => omega
      | succ h =>
        rcases ih (by omega) (by omega : b ≤ h) v with left | ⟨P,hp,hP⟩
        · exact .inl (e.symm ▸ scalar_step p A.w left)
        · right; refine ⟨P,hp,?_⟩
          exact (by
            have k := scalar_step p A.w hP
            rw [← fork_conj_scalar P hp 1, ← fork_conj_linear] at k
            exact (congrArg (fun D => World p a (h+1) (forkConj P D)) e).mpr k)
    · exact .inr (align pr ha (shallow (by omega : 2 ≤ b+1) w) hz h)

open ActionLaw
def Holds (p a : Int) (b : Nat) (q : Body n) :=
  ∃ v : Fin n → SixMatrix, (∀ i, World p a b (v i)) ∧ sat v q

def prof (p : Int) (a : Bool → Int) (h : Nat) (q : Body n) : Cutoffs.Profile :=
  fun s i => 0 < i ∧ i ≤ h ∧ Holds p (a s) i q

theorem down (p : Int) (a : Bool → Int) (h : Nat) (q : Body n) :
    Cutoffs.Downward h (prof p a h q) := by
  constructor
  · constructor <;> rintro ⟨lo,hi,v,hv,hq⟩ <;>
      exact ⟨lo,hi,v,fun i => one_transfer _ (hv i),hq⟩
  constructor
  · rintro s i ⟨lo,hi,_⟩;exact ⟨lo,hi⟩
  rintro s i j lo le ⟨_,hi,v,hv,hq⟩
  exact ⟨lo,Nat.le_trans le hi,v,fun k => shallow le (hv k),hq⟩

theorem cover (pr : PrimeBlock p) {a : Bool → Int} (ha : ∀ s, ¬ p ∣ a s)
    (h : Nat) (q : Body 1) : Cutoffs.Coverage h (prof p a h q) := by
  rintro s b ⟨pos,le,v,hv,hq⟩
  rcases move_one pr (ha s) (a (!s)) pos le (hv 0) with other | ⟨P,hp,H⟩
  · exact .inl ⟨pos,le,v, fun i => by rw [show i = 0 by omega]; exact other, hq⟩
  · exact .inr ⟨by omega,by omega,fun i => forkConj P (v i),
      fun i => by rw [show i = 0 by omega]; exact H, (sat_conj P hp v q).mpr hq⟩
end Splitting.Actions.Witness
