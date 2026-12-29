import Splitting.Coordinates

/-! What a finite inspection can miss, and one concrete periodic test. -/
namespace Splitting
open Term

def four (x : Term) := decide (weight x % 4 = 0)

theorem four_object : Respects four := by
  intro x y h
  simp only [four,(weight_iff x y).mp h]

theorem two_bad : Like four c ∧ Like four two ∧ ¬ Like four a := by
  simp only [reflection]
  refine ⟨?_,?_,fun h => Bool.noConfusion (h a)⟩
  all_goals
    intro x
    rw [Bool.eq_iff_iff]
    simp [four,two,weight,reflected]
    omega

def Trial := Term × Term × Term

def result (d : Term) (t : Trial) := law d t.1 t.2.1 ◇ t.2.2

def ceilingOf : List Trial → Int
  | [] => 0
  | t::ts => max (weight (result a t)) (max (weight (result b t)) (ceilingOf ts))

theorem covers_both (ts : List Trial) (t : Trial) (h : t ∈ ts) :
    weight (result a t) ≤ ceilingOf ts ∧ weight (result b t) ≤ ceilingOf ts := by
  induction ts with
  | nil => contradiction
  | cons s ts ih =>
    simp only [List.mem_cons] at h
    rw [ceilingOf]
    rcases h with rfl | k
    · omega
    · have hh := ih k
      omega

def atValue (n : Int) (x : Term) := decide (weight x = n)

theorem at_value_object (n : Int) : Respects (atValue n) := by
  intro x y h
  simp only [atValue,(weight_iff x y).mp h]

theorem seen_elsewhere (n : Int) : ¬Blind (atValue n) := by
  intro h
  have k := (periodic (at_value_object n)).mp h (showForm (readInt n))
  rw [Bool.eq_iff_iff] at k
  simp only [atValue,weight,weight_onto,decide_eq_true_eq] at k
  have bad := k.mpr trivial
  omega

theorem finite_misses (ts : List Trial) :
    ∃ q : Term → Bool, Respects q ∧ ¬Blind q ∧
      ∀ t ∈ ts, q (result a t) = false ∧ q (result b t) = false := by
  refine ⟨atValue (ceilingOf ts + 1),at_value_object _,seen_elsewhere _,?_⟩
  intro t ht
  have w := covers_both ts t ht
  simp only [atValue,decide_eq_false_iff_not]
  omega

/-- An actual two-state observation can induce infinitely many context classes. -/
theorem distinct_records (i j : Int) :
    record lamp (showForm (readInt i)) = record lamp (showForm (readInt j)) ↔ i = j := by
  rw [lamp_complete,weight_iff,weight_onto,weight_onto]

theorem marker_free (d x y : Term) :
    act (mirror d) (act (mirror x) y) ≃ₛ law d x y :=
  (change_data _ (acted_mirror _ _)).trans (two_flips _ _)

end Splitting
