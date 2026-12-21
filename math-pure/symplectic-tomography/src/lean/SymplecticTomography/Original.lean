import SymplecticTomography.Normalization

/-! With only original columns, the target is the unique representative with
unit first-block diagonal. The lower bound follows by appending g lengths. -/
noncomputable section
open Matrix Set

namespace SymplecticTomography

abbrev Strict (ι : Type) [LinearOrder ι] := {p : ι × ι // p.1 < p.2}

variable {ι : Type} [Fintype ι] [LinearOrder ι] {G H : Form ι}

theorem diagonal_count :
    Fintype.card ι + Fintype.card (Strict ι) = Fintype.card (Up ι) := by
  let f : ι ⊕ Strict ι → Up ι := Sum.elim (fun i => ⟨(i,i), le_rfl⟩)
    (fun a => ⟨a.val, a.property.le⟩)
  have hi : Function.Injective f := by
    rintro (i | ⟨⟨i,j⟩,h⟩) (k | ⟨⟨k,l⟩,h'⟩) hEq
    · exact congrArg Sum.inl (congrArg (fun a : Up ι => a.val.1) hEq)
    · have ha : (i,i) = (k,l) := congrArg Subtype.val hEq
      exact False.elim (h'.ne ((Prod.mk.inj ha).1.symm.trans (Prod.mk.inj ha).2))
    · have ha : (i,j) = (k,k) := congrArg Subtype.val hEq
      exact False.elim (h.ne ((Prod.mk.inj ha).1.trans (Prod.mk.inj ha).2.symm))
    · exact congrArg Sum.inr (Subtype.ext (congrArg (@Subtype.val _ (fun a : ι × ι => a.1 ≤ a.2)) hEq))
  have hs : Function.Surjective f := by
    rintro ⟨⟨i,j⟩,h⟩
    change i ≤ j at h
    rcases h.eq_or_lt with rfl | hij
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr ⟨(i,j), hij⟩, rfl⟩
  rw [← Fintype.card_sum, Fintype.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)]

omit [LinearOrder ι] in
theorem count_split : budget ι = Fintype.card ι + Fintype.card ι ^ 2 := by
  unfold budget
  ring

namespace Original
abbrev Query (ι : Type) := Phase ι × Phase ι

def observe (a : Query ι) := axisMeet a.1 a.2

def left (a : Strict ι) : Query ι := (.inl a.val.1, .inl a.val.2)
def right (a : Up ι) : Query ι := (.inl a.val.1, .inr a.val.2)

def design (ι : Type) [Fintype ι] [LinearOrder ι] : List (Query ι) :=
  schedule left ++ schedule right

theorem design_length : (design ι).length = Fintype.card ι ^ 2 := by
  rw [design, List.length_append, schedule_length, schedule_length]
  have hr := up_card (ι := ι)
  rw [count_split] at hr
  have hc := diagonal_count (ι := ι)
  omega

theorem measured (he : ∀ q ∈ design ι, observe q G = observe q H) : angleMatch G H := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · exact he _ (List.mem_append_left _ (in_schedule left ⟨(i,j), h⟩))
  · exact he _ (List.mem_append_right _ (in_schedule right ⟨(i,j), h⟩))

theorem fixed : Fixed observe normalized (model ι) (design ι) :=
  fun _ hg _ hh he => normalized_eq hg hh (measured he)

theorem design_iff (hg : G ∈ model ι) (hh : H ∈ model ι) :
    (∀ q ∈ design ι, observe q G = observe q H) ↔ paired G H := by
  rw [orbit_iff hg hh]
  exact ⟨fun h => all_angles hg hh (normalized_eq hg hh (measured h)), fun h q _ => h q.1 q.2⟩

def extra (i : ι) : Probe (Phase ι) := .cut (axis (.inl i))

theorem append_lengths {t : Set (Form ι)} (ht : t ⊆ model ι)
    (hn : ∀ G ∈ t, ∀ H ∈ t, normalized G = normalized H) :
    Fixed readRank id t (schedule extra) := by
  intro G hg H hh he
  have hm := all_angles (ht hg) (ht hh) (hn G hg H hh)
  refine mixed_unique (ht hg) (ht hh) ?_ ⟨fun _ _ _ => hm _ _, fun _ _ _ => hm _ _⟩
  intro i
  have h := he _ (in_schedule extra i)
  simp only [extra, readRank, energy_axis] at h
  exact (tail_inj (ht hg).1.diag_pos.le (ht hh).1.diag_pos.le).mp h

end Original

theorem original_optimal [Nonempty ι] (n : ℕ) :
    Solves Original.observe normalized n (model ι) ↔ Fintype.card ι ^ 2 ≤ n := by
  constructor
  · intro h
    have hr : Solves readRank normalized n (model ι) :=
      h.simulate fun q => ⟨.meet (axis q.1) (axis q.2), fun _ _ _ _ h => h⟩
    have hb := rank_lower (hr.follow (z := id) (m := Fintype.card ι)
      fun _ ht hn => by simpa only [schedule_length] using (Original.append_lengths ht hn).solves)
    rw [count_split] at hb
    omega
  · intro hn
    apply (Original.fixed (ι := ι)).solves.extend
    rwa [Original.design_length]

end SymplecticTomography

