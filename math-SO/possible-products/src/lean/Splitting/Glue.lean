import Splitting.GlueCore

namespace Splitting.Gluing
open Splitting Splitting.Term Splitting.Marks Splitting.Panels

variable {I : Type} {A D : I → Term} {F : I → Term → Bool}
variable {d s u v : Term} {q : Reader} {H : Term → Bool}

/-- The common anchor is at C after translating the settings. -/
def AtHome (D : I → Term) (F : I → Term → Bool) (H : Term → Bool) : Prop :=
  ∀ i j, ∃ q : Reader, Respects q ∧ (∀ x, H x = bit q c x) ∧
    (∀ x, F i x = bit q (D i) x) ∧ (∀ x, F j x = bit q (D j) x)

theorem glue_at_home (o : I) (h : AtHome D F H) : Allows D F := by
  obtain ⟨r,hr,home,_,_⟩ := h o o
  by_cases someRow : ∃ i, ¬ D i ≃ₛ c
  · let f : I → Reader := fun i => Classical.choose (h i i)
    have hf (i : I) : Respects (f i) ∧ (∀ x, H x = bit (f i) c x) ∧
        (∀ x, F i x = bit (f i) (D i) x) ∧ (∀ x, F i x = bit (f i) (D i) x) :=
      Classical.choose_spec (h i i)
    have samples : Samples D r f := by
      refine ⟨hr, fun i => (hf i).1, ?_, ?_⟩
      · intro i
        exact turn_unique hr (hf i).1 (fun x => (home x).symm.trans ((hf i).2.1 x))
      · intro i j
        obtain ⟨q,hq,eq,ei,ej⟩ := h i j
        have same (k : I) (e : ∀ x, F k x = bit q (D k) x) :
            repeated (f k) (D k) = repeated q (D k) :=
          repeated_same (hf k).1 hq
            (turn_unique (hf k).1 hq (fun x => ((hf k).2.1 x).symm.trans (eq x)))
            (turn_unique (hf k).1 hq (fun x => ((hf k).2.2.1 x).symm.trans (e x)))
        exact ⟨q,hq,same i ei,same j ej⟩
    obtain ⟨q,hq,_,all⟩ := sample_glue samples someRow
    exact ⟨q,hq,fun i x => ((hf i).2.2.1 x).trans
      (turn_agreement (hf i).1 hq (all i).symm x)⟩
  · refine ⟨r,hr,?_⟩
    intro i x
    have ei : D i ≃ₛ c := Classical.byContradiction (fun n => someRow ⟨i,n⟩)
    obtain ⟨q,hq,eq,row,_⟩ := h i i
    rw [row,bit_same hq ei (.inl (.refl x)),← eq,home,bit_same hr ei (.inl (.refl x))]

theorem bit_rebase (hq : Respects q) (e : s ◇ u ≃ₛ v) (x : Term) :
    bit (fun t => q (t ◇ u)) s x = bit q v x := by
  have atx (y : Term) : q (y ◇ s ◇ u) = q (y ◇ v) :=
    hq _ _ ((Eqv.assoc _ _ _).trans (.pair (.refl y) e))
  simp only [bit,atx]

/-- Tests through a single anchor suffice in the unrestricted row problem.
The same tag can be chosen twice, including the anchor itself. -/
theorem allows_anchor (o : I)
    (h : ∀ i j, ∃ q : Reader, Respects q ∧
      (∀ x, F o x = bit q (A o) x) ∧ (∀ x, F i x = bit q (A i) x) ∧
      (∀ x, F j x = bit q (A j) x)) : Allows A F := by
  let B : I → Term := fun i => gap (A i) (A o)
  have align : Aligned A B := .inl ⟨mirror (A o),fun _ => .refl _⟩
  apply transport_record align
  apply glue_at_home (H := F o) o
  intro i j
  obtain ⟨q,hq,eo,ei,ej⟩ := h i j
  refine ⟨fun t => q (t ◇ A o),fun _ _ k => hq _ _ (.pair k (.refl _)),?_,?_,?_⟩
  · exact fun x => (eo x).trans (bit_rebase hq (first_neutral _) x).symm
  · exact fun x => (ei x).trans (bit_rebase hq (place _ _) x).symm
  · exact fun x => (ej x).trans (bit_rebase hq (place _ _) x).symm

/-- In each occupied range, choose one tag and demand every triple through it.
No relation between the readers for different triples is presupposed. -/
def RangeAnchors (d : Term) (A : I → Term) (F : I → Term → Bool) : Prop :=
  ∀ u, Nonempty (Region d A u) → ∃ o : Region d A u, ∀ i j : Region d A u,
    ∃ q : Reader, Respects q ∧
      (∀ x, F o.val x = deviceBit q d (A o.val) x) ∧
      (∀ x, F i.val x = deviceBit q d (A i.val) x) ∧
      (∀ x, F j.val x = deviceBit q d (A j.val) x)

/-- Local names in a range can be chosen by any chart. A shift moves its
chosen anchor to C, where the construction of the common reader applies. -/
theorem panel_anchored (hd : ¬ d ≃ₛ c) :
    Panel d A F ↔ RangeAnchors d A F := by
  constructor
  · rintro ⟨q,hq,all⟩ u ⟨o⟩
    exact ⟨o,fun i j => ⟨q,hq,all o.val,all i.val,all j.val⟩⟩
  · intro h
    apply (fibre_factorization hd A F).mpr
    intro u L chart
    by_cases hn : Nonempty (Region d A u)
    · obtain ⟨o,atO⟩ := h u hn
      apply allows_anchor o
      intro i j
      obtain ⟨q,hq,eo,ei,ej⟩ := atO i j
      refine ⟨pullReader d u q,pull_ok _ _ hq,?_,?_,?_⟩
      · exact fun x => (eo x).trans (transferred_bit hq (.inl (.refl d)) (chart o) x).symm
      · exact fun x => (ei x).trans (transferred_bit hq (.inl (.refl d)) (chart i) x).symm
      · exact fun x => (ej x).trans (transferred_bit hq (.inl (.refl d)) (chart j) x).symm
    · exact ⟨fun _ => false,fun _ _ _ => rfl,fun i => False.elim (hn ⟨i⟩)⟩

/-- Every triple admits a reader, with repetitions covering one or two rows.
No separation assumption is needed on the tags. -/
theorem panel_of_triples (hd : ¬ d ≃ₛ c)
    (h : ∀ i j k : I, ∃ q : Reader, Respects q ∧
      (∀ x, F i x = deviceBit q d (A i) x) ∧
      (∀ x, F j x = deviceBit q d (A j) x) ∧
      (∀ x, F k x = deviceBit q d (A k) x)) : Panel d A F := by
  apply (panel_anchored hd).mpr
  rintro u ⟨o⟩
  exact ⟨o,fun i j => h o.val i.val j.val⟩

theorem complete_rows (hd : ¬ d ≃ₛ c) :
    Panel d A F ↔ ∀ i j k : I, ∃ q : Reader, Respects q ∧
      (∀ x, F i x = deviceBit q d (A i) x) ∧
      (∀ x, F j x = deviceBit q d (A j) x) ∧
      (∀ x, F k x = deviceBit q d (A k) x) := by
  constructor
  · rintro ⟨q,hq,all⟩ i j k
    exact ⟨q,hq,all i,all j,all k⟩
  · exact panel_of_triples hd

/-- With three or more distinct settings one can insist on three distinct
tags. A smaller panel would make that restricted hypothesis vacuous. -/
theorem complete_distinct (hd : ¬ d ≃ₛ c) (ha : Separate A)
    (slots : AtLeastThree I) :
    Panel d A F ↔ ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      ∃ q : Reader, Respects q ∧
        (∀ x, F i x = deviceBit q d (A i) x) ∧
        (∀ x, F j x = deviceBit q d (A j) x) ∧
        (∀ x, F k x = deviceBit q d (A k) x) := by
  constructor
  · rintro ⟨q,hq,all⟩ i j k _ _ _
    exact ⟨q,hq,all i,all j,all k⟩
  intro h
  let reads (q : Reader) (i : I) := ∀ x, F i x = deviceBit q d (A i) x
  have two (i j : I) (ne : i ≠ j) : ∃ q, Respects q ∧ reads q i ∧ reads q j := by
    obtain ⟨k,ki,kj⟩ := third_slot ha slots i j
    obtain ⟨q,hq,hi,hj,_⟩ := h i j k ne (Ne.symm ki) (Ne.symm kj)
    exact ⟨q,hq,hi,hj⟩
  have pair (i j : I) : ∃ q, Respects q ∧ reads q i ∧ reads q j := by
    by_cases ij : i = j
    · subst j
      obtain ⟨k,ki,_⟩ := third_slot ha slots i i
      obtain ⟨q,hq,hi,_⟩ := two i k (Ne.symm ki)
      exact ⟨q,hq,hi,hi⟩
    · exact two i j ij
  apply panel_of_triples hd
  intro i j k
  by_cases ij : i = j
  · subst j
    obtain ⟨q,hq,hi,hk⟩ := pair i k
    exact ⟨q,hq,hi,hi,hk⟩
  by_cases ik : i = k
  · subst k
    obtain ⟨q,hq,hi,hj⟩ := pair i j
    exact ⟨q,hq,hi,hj,hi⟩
  by_cases jk : j = k
  · subst k
    obtain ⟨q,hq,hi,hj⟩ := pair i j
    exact ⟨q,hq,hi,hj,hj⟩
  · exact h i j k ij ik jk

/-- Pairwise realization at coefficient A is automatic for valid rows with
distinct settings. The two requested tags themselves need not differ. -/
theorem any_two_rows (ha : Separate A) (ok : ∀ i, ValidRow (F i)) (i j : I) :
    ∃ q : Reader, Respects q ∧
      (∀ x, F i x = deviceBit q a (A i) x) ∧
      (∀ x, F j x = deviceBit q a (A j) x) := by
  let U : Lane := ⟨A i,F i,ok i⟩
  by_cases ne : i = j
  · subst j
    let V : Lane := ⟨a ◇ A i,F i,ok i⟩
    have sep : ¬ U.center ≃ₛ V.center := fun e =>
      distinct_letters.2.2 (cancel (e.symm.trans (first_neutral (A i)).symm))
    obtain ⟨q,hq,ei,_⟩ := realize_lanes sep
    have here (x : Term) : F i x = deviceBit q a (A i) x := by
      rw [device_bit hq]
      exact (ei x).symm
    exact ⟨q,hq,here,here⟩
  · let V : Lane := ⟨A j,F j,ok j⟩
    have sep : ¬ U.center ≃ₛ V.center := fun e => ne (ha _ _ e)
    obtain ⟨q,hq,ei,ej⟩ := realize_lanes sep
    refine ⟨q,hq,?_,?_⟩
    · intro x
      rw [device_bit hq]
      exact (ei x).symm
    · intro x
      rw [device_bit hq]
      exact (ej x).symm

/-- The only difference is at C on the input class of A up to reversal. -/
def oneSwitch : Pattern
  | .first => bit (point a) c
  | .second => blank
  | .third => blank

theorem one_switch_valid : WellFormed oneSwitch := by
  intro i
  cases i with
  | first => exact ⟨fun _ _ e => bit_same (point_ok a) (.refl c) e,
      fun _ e => bit_trivial (point_ok a) e⟩
  | second | third => exact blank_valid

theorem sharp_rows :
    (∀ i j : Slot, ∃ q : Reader, Respects q ∧
      (∀ x, oneSwitch i x = deviceBit q a (panel i) x) ∧
      (∀ x, oneSwitch j x = deviceBit q a (panel j) x)) ∧
    ¬ Panel a panel oneSwitch := by
  have sep : Separate panel := by
    intro i j k
    rw [normal_iff] at k
    cases i <;> cases j <;> first | rfl | exact False.elim (absurd k (by decide))
  refine ⟨any_two_rows sep one_switch_valid,?_⟩
  intro h
  obtain ⟨q,hq,rows⟩ := (reference_allows oneSwitch).mp h
  have e := reference_identity q hq
  change xor (xor (bit q (panel .first) a) (bit q (panel .second) (a ◇ a)))
    (bit q (panel .third) a) = false at e
  change ∀ i x, oneSwitch i x = bit q (panel i) x at rows
  rw [← rows,← rows,← rows] at e
  exact absurd e (by decide)

theorem one_switch_input (x : Term) :
    oneSwitch .first x = true ↔ SameTest x a := by
  have h := point_exact a c x
  change (oneSwitch .first x ≠ false) ↔ ¬ a ≃ₛ c ∧ SameTest x (a ◇ mirror c) at h
  have e : a ◇ mirror c ≃ₛ a := neutral a
  have k : SameTest x (a ◇ mirror c) ↔ SameTest x a := by
    constructor
    · rintro (p|p)
      · exact .inl (p.trans e)
      · exact .inr (p.trans (mirror_congr e))
    · rintro (p|p)
      · exact .inl (p.trans e.symm)
      · exact .inr (p.trans (mirror_congr e.symm))
  rw [k, and_iff_right distinct_letters.2.2] at h
  rw [← h]
  cases oneSwitch .first x <;> decide

/-- On C, A, AA, AAA the two indicated triples suffice. Agreement of the
two readers at A and AA determines their comparisons at every setting. -/
theorem two_triples_four (H R S V : Reader)
    (left : ∃ q : Reader, Respects q ∧ (∀ x, H x = bit q c x) ∧
      (∀ x, R x = bit q a x) ∧ (∀ x, S x = bit q (a ◇ a) x))
    (right : ∃ r : Reader, Respects r ∧ (∀ x, R x = bit r a x) ∧
      (∀ x, S x = bit r (a ◇ a) x) ∧ (∀ x, V x = bit r (a ◇ a ◇ a) x)) :
    ∃ q : Reader, Respects q ∧ (∀ x, H x = bit q c x) ∧
      (∀ x, R x = bit q a x) ∧ (∀ x, S x = bit q (a ◇ a) x) ∧
      (∀ x, V x = bit q (a ◇ a ◇ a) x) := by
  obtain ⟨q,hq,hc,ha,haa⟩ := left
  obtain ⟨r,hr,ka,kaa,kaaa⟩ := right
  have recov : Recovers (PairOf a (a ◇ a)) :=
    (recovers_iff _).mpr ((two_settings _ _).mpr (.inl (.refl _)))
  have agree : ∀ t, Intact r q t := by
    apply recov r q hr hq
    rintro t (rfl|rfl) x
    · exact (ka x).symm.trans (ha x)
    · exact (kaa x).symm.trans (haa x)
  exact ⟨q,hq,hc,ha,haa,fun x => (kaaa x).trans (agree _ x)⟩

def spacedFour (v : Term) : Prop :=
  v = c ∨ v = strokes 2 ∨ v = strokes 5 ∨ v = strokes 7

/-- C, AA, AAAAA, AAAAAAA generate all comparisons, yet no pair in the
family does. The three-row theorem needs no generating common pair. -/
theorem no_generating_pair :
    Recovers spacedFour ∧
    ∀ u, spacedFour u → ∀ v, spacedFour v → ¬ Recovers (PairOf u v) := by
  constructor
  · have hc : spacedFour c := .inl rfl
    apply (complete_criterion hc).mpr
    have s2 : Span spacedFour c (strokes 2) :=
      .transport (.diff _ (.inr (.inl rfl))) (neutral _)
    have s5 : Span spacedFour c (strokes 5) :=
      .transport (.diff _ (.inr (.inr (.inl rfl)))) (neutral _)
    exact .transport (.combine s5 (.reverse (.combine s2 s2))) (by rw [normal_iff]; decide)
  · intro u hu v hv h
    have k := (two_settings u v).mp ((recovers_iff _).mp h)
    simp only [Adjacent,normal_iff] at k
    rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;>
      exact absurd k (by decide)

/-- Place C,A,AA inside the range of C for the coefficient AA. -/
def insideThree (i : Slot) : Term := embedAt two c (panel i)

theorem external_range : ¬ InFibre two c a := by
  rintro ⟨z,k⟩
  have h := toggle_object _ _ k
  change xor (xor (toggle z) (toggle z)) false = true at h
  revert h
  cases toggle z <;> decide

theorem outside_anchor_dark (q : Reader) (x : Term) :
    blank x = deviceBit (liftReader two c q) two a x := by
  have dark (t : Term) : liftReader two c q (act two t ◇ a) = false := by
    apply outside_dark
    intro h
    exact external_range (fibre_trans h (fibre_symm ⟨t,.refl _⟩))
  rw [device_bit (lift_ok _ _ _),bit, dark, (lift_ok _ _ _) _ _
    (.pair (must_reverse (lawful two) x).symm (.refl a)), dark]
  rfl

/-- Every triple consisting of the external row A (all agreement) and two
local rows admits a detector. The three inner rows by themselves do not.
Consequently the anchor condition really is local to a range. -/
theorem outside_anchor_fails :
    Separate insideThree ∧ (∀ i, ¬ insideThree i ≃ₛ a) ∧
    (∀ i j : Slot, ∃ q : Reader, Respects q ∧
      (∀ x, blank x = deviceBit q two a x) ∧
      (∀ x, oneSwitch i x = deviceBit q two (insideThree i) x) ∧
      (∀ x, oneSwitch j x = deviceBit q two (insideThree j) x)) ∧
    ¬ Panel two insideThree oneSwitch := by
  have hd : ¬ two ≃ₛ c := by rw [normal_iff]; decide
  have h : Chart two c insideThree panel := fun _ => .refl _
  refine ⟨?_,?_,?_,?_⟩
  · intro i j k
    rw [normal_iff] at k
    cases i <;> cases j <;> first | rfl | exact False.elim (absurd k (by decide))
  · intro i
    cases i <;> rw [normal_iff] <;> decide
  · intro i j
    obtain ⟨q,hq,ei,ej⟩ := sharp_rows.1 i j
    have ok := lift_ok two c q
    have reads (k : Slot) (x : Term) :
        deviceBit q a (panel k) x = deviceBit (liftReader two c q) two (insideThree k) x := by
      rw [← transferred_bit ok (.inl (.refl two)) (h k), recover_reader hd hq, device_bit hq]
      rfl
    exact ⟨_,ok,outside_anchor_dark q,fun x => (ei x).trans (reads i x),
      fun x => (ej x).trans (reads j x)⟩
  · intro g
    exact sharp_rows.2 ((reference_allows _).mpr ((chart_panel hd h).mp g))

end Splitting.Gluing
