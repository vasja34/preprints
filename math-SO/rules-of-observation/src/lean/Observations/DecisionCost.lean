import Observations.Remainder

/-! Two calls to one minimum-space recurrence, with separate base
charges. Every block list returned with a true verdict meets both bounds. -/
namespace Observations.Examples

def pass (m c k t w b : Nat) :=
  (pick m (min c (k - (w+c))) c).filter (fun s =>
    decide (w + cost s ≤ k ∧ b + space s ≤ 2^t))

def pairPlan (m c k t : Nat) := pass m c k t 0 0
def signPlan (m c k t : Nat) := pass m (c-(m-1)) k t (m+3) (2*slots (m+1))

variable {m c k t w b : Nat} {s : List Nat}

theorem charges (p : pass m c k t w b = some s) :
    Valid m s ∧ s.sum = c ∧ w + cost s ≤ k ∧ b + space s ≤ 2^t := by
  rw [pass,Option.filter_eq_some_iff] at p
  have h := pick_sound p.1
  exact ⟨h.1,h.2.1,of_decide_eq_true p.2⟩

theorem length_le (p : Valid m s) : s.length ≤ s.sum := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    obtain ⟨⟨l,_⟩,v⟩ := valid_cons.mp p
    have := ih v
    rw [List.length_cons,List.sum_cons]
    omega

theorem pass_ok :
    pass m c k t w b ≠ none ↔
      ∃ s, Valid m s ∧ s.sum = c ∧ w + cost s ≤ k ∧ b + space s ≤ 2^t := by
  constructor
  · intro e
    cases p : pass m c k t w b with
    | none => contradiction
    | some s => exact ⟨s,charges p⟩
  rintro ⟨s,v,g,d,e⟩
  have := length_le v
  unfold cost at d
  have h : Candidate m c (min c (k-(w+c))) s := ⟨v,g,by omega⟩
  obtain ⟨u,l,t'⟩ := pick_optimal h
  obtain ⟨_,a,b'⟩ := pick_sound l
  have r : pass m c k t w b = some u := by
    rw [pass,Option.filter_eq_some_iff]
    exact ⟨l,decide_eq_true (by unfold cost; omega)⟩
  rw [r]
  simp

theorem pair_decision : pairPlan m c k t ≠ none ↔ Feasible m c k t := by
  simp only [pairPlan,pass_ok,Nat.zero_add,Feasible,Fits]

theorem sign_decision (hm : 2 ≤ m) (hc : m ≤ c) :
    signPlan m c k t ≠ none ↔ Expresses m c k t (fun e => 0 < e) := by
  rw [sign_price hm hc]
  exact pass_ok

theorem unrestricted_sets (hm : 2 ≤ m) (hc : m ≤ c) (R : Int → Prop) :
    (∃ k t, Expresses m c k t R) ↔ TwoBits R := by
  constructor
  · rintro ⟨k,t,p⟩
    exact two_bits hc (by omega) p
  intro a
  let s := List.replicate (c-(m-1)) 1
  have v : Valid m s := valid_copies (by decide) (by omega)
  have g : s.sum = c-(m-1) := by simp [s,List.sum_replicate_nat]
  have p : Fee m c (m+3+cost s) (2 * slots (m+1) + space s) :=
    ⟨s,v,g,Nat.le_refl _,Nat.le_of_lt Nat.lt_two_pow_self⟩
  exact ⟨_,_,buy_both hm hc p a⟩

theorem exposed_cases :
    signPlan 2 2 6 4 = none ∧ signPlan 2 2 7 3 = none ∧ signPlan 2 2 7 4 = some [1] ∧
    signPlan 5 12 18 5 = some [4,4] ∧ signPlan 5 12 17 6 = none ∧
    pairPlan 5 12 15 4 = none ∧ pairPlan 5 12 16 4 = some [3,3,3,3] := by
  decide

end Observations.Examples
