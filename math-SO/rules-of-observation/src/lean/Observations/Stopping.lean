import Observations.Visits

/-! One device-independent test on finite answer prefixes. Its cutoff
witness depends on the device and is never supplied to the observer. -/
namespace Observations.Trials
open Signed Handle

def checkParity (r : Reply) := !(xor (xor r.1 r.2.1) r.2.2)

def verdict (log : List Reply) : Option Bool :=
  if log.all checkParity then
    if log.countP (·.1) = 2 ∧ log.countP (·.2.1) = 2 ∧ log.countP (·.2.2) = 2
    then some true else none
  else some false

variable {s : Device}

theorem parity_list (r : List Reply) : r.all checkParity = true ↔ ∀ a ∈ r, Even a := by
  simp [List.all_eq_true,checkParity,Even]

theorem yes_stop (log : List Reply) : verdict log = some true ↔
    (∀ a ∈ log, Even a) ∧ twice log := by
  unfold twice verdict
  rw [← parity_list]
  split <;> simp_all

theorem no_stop (log : List Reply) : verdict log = some false ↔
    ¬(∀ a ∈ log, Even a) := by
  rw [← parity_list]
  unfold verdict
  split <;> simp_all

theorem good_prefix (g : Law s) (n : Nat) : ∀ a ∈ scanNames s n, Even a := by
  intro a e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
  exact g _ (cut_point _)

theorem covered_prefix (h : Legal s) (n : Nat) (p : twice (scanNames s n))
    (g : ∀ a ∈ scanNames s n, Even a) : Law s := by
  apply (singleton_law h).mpr
  intro i
  apply g
  rw [scan_table h n,incidence h i]
  exact List.mem_map.mpr ⟨_,(both_ends h n).mp p i,rfl⟩

theorem stop_correct (h : Legal s) (n : Nat) (b : Bool)
    (x : verdict (scanNames s n) = some b) : b = true ↔ Law s := by
  cases b with
  | false =>
    have y := (no_stop _).mp x
    simp only [Bool.false_eq_true,false_iff]
    exact fun g => y (good_prefix g n)
  | true =>
    obtain ⟨g,p⟩ := (yes_stop _).mp x
    exact ⟨fun _ => covered_prefix h n p g, fun _ => rfl⟩

theorem terminates (h : Legal s) :
    ∃ n b, verdict (scanNames s n) = some b := by
  let n := radius (addressList.map (loc s))
  have p : twice (scanNames s n) :=
    (both_ends h n).mpr fun i => (visited _ _).mpr (address_bound s i)
  by_cases g : ∀ a ∈ scanNames s n, Even a
  · exact ⟨n,true,(yes_stop _).mpr ⟨g,p⟩⟩
  exact ⟨n,false,(no_stop _).mpr g⟩

theorem search_written :
    ∃ (questions : Nat → List Term) (stop : List Reply → Option Bool),
    (∀ n, ∃ x y, questions (n+1) = questions n ++ [x,y]) ∧
    ∀ s, Legal s → (∃ n b, stop ((questions n).map (written s)) = some b) ∧
        (∀ n b, stop ((questions n).map (written s)) = some b → (b = true ↔ Law s)) := by
  refine ⟨fun n => (visit n).map nameOf,verdict,?_,?_⟩
  · intro n
    simp [visit]
  intro s h
  simp only [List.map_map,Function.comp_def]
  exact ⟨terminates h,stop_correct h⟩

end Observations.Trials
