import Observations.Moving

/-! A fixed trial sees two lists, in the selected orders. Interleaving
the two kinds of requests in any fixed pattern gives the same access. -/
namespace Observations.Trials
open Signed Handle

def Sufficient (H : List Handle) (N : List Term) :=
  ∃ decideLaw : List Reply → List Reply → Bool,
  ∀ s : Device, Legal s →
    (decideLaw (H.map (query s)) (N.map (written s)) = true ↔ Law s)

theorem fixed_criterion (H : List Handle) (N : List Term) :
    Sufficient H N ↔ Enough H := by
  constructor
  · rintro ⟨f,e⟩
    apply Classical.byContradiction
    intro p
    obtain ⟨s,t,h,g,a,b,k,l⟩ := hidden p N
    have j : N.map (written s) = N.map (written t) :=
      List.map_congr_left fun i hi => (l i hi).1.trans (l i hi).2.symm
    have q := (e s h).mpr a
    rw [k,j] at q
    exact b ((e t g).mp q)
  exact fun p => ⟨fun z _ => checkFixed H z,fun _ h => fixed_verdict h p⟩

theorem no_fixed_pair (i j : Handle) (N : List Term) : ¬ Sufficient [i,j] N := by
  rw [fixed_criterion]
  cases i <;> cases j <;> unfold Enough <;> decide

theorem no_fixed_single (i : Handle) (N : List Term) : ¬ Sufficient [i] N := by
  rw [fixed_criterion]
  cases i <;> unfold Enough <;> decide

theorem fixed_three (N : List Term) : Sufficient [mp,lp,rp] N :=
  (fixed_criterion _ _).mpr (by unfold Enough; decide)

theorem fixed_four (N : List Term) : Sufficient [lp,lm,rp,rm] N :=
  (fixed_criterion _ _).mpr (by unfold Enough; decide)

/-- Newest reply first. A deterministic decision at a bounded depth may
pad an early stop and reconstruct the questions from the earlier replies. -/
def runNames (s : Device) (ask : List Reply → Term) : Nat → List Reply → List Reply
  | 0, h => h
  | n+1, h => runNames s ask n (written s (ask h) :: h)

def silentNames (ask : List Reply → Term) : Nat → List Reply → List Term
  | 0, _ => []
  | n+1, h => ask h :: silentNames ask n (quiet :: h)

theorem silent_run (s : Device) (ask : List Reply → Term) (n : Nat) (log : List Reply)
    (h : ∀ p ∈ silentNames ask n log, written s p = quiet) :
    runNames s ask n log = List.replicate n quiet ++ log := by
  induction n generalizing log with
  | zero => rfl
  | succ n ih =>
    rw [runNames,h _ (List.mem_cons_self ..),ih _ (fun _ m => h _ (List.mem_cons_of_mem _ m))]
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]

theorem unbounded_names (n : Nat) (ask : List Reply → Term) (decode : List Reply → Bool) :
    ¬(∀ s, Legal s → (decode (runNames s ask n []) = true ↔ Law s)) := by
  intro v
  obtain ⟨s,t,h,g,a,b,_,l⟩ := hidden (H:=[]) (by unfold Enough; decide) (silentNames ask n [])
  have e := (v s h).mpr a
  rw [silent_run s ask n [] (fun i hi => (l i hi).1),
      ← silent_run t ask n [] (fun i hi => (l i hi).2)] at e
  exact b ((v t g).mp e)

end Observations.Trials
