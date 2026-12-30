import Splitting.Names

namespace Splitting.Marks
open Splitting Splitting.Term

inductive Slot where
  | first | second | third

def layout (u v w : Term) : Slot → Term
  | .first => u
  | .second => v
  | .third => w

def deviceBit (q : Reader) (d u x : Term) : Bool :=
  xor (q (law d x a ◇ u)) (q (law (mirror d) x a ◇ u))

abbrev Pattern := Slot → Term → Bool

def recorded (q : Reader) (d u v w : Term) : Pattern :=
  fun i x => deviceBit q d (layout u v w i) x

def Possible (d u v w : Term) (F : Pattern) : Prop :=
  ∃ q : Reader, Respects q ∧ ∀ i x, F i x = recorded q d u v w i x

def MatchesReference (d u v w : Term) : Prop :=
  ∀ F, Possible d u v w F ↔ Possible a c a (a ◇ a) F

def Progression (d u v w : Term) : Prop :=
  ∃ e, SameTest e d ∧ v ≃ₛ u ◇ e ∧ w ≃ₛ u ◇ e ◇ e

def EvenTrial (d u v w : Term) : Prop :=
  ∀ q : Reader, Respects q →
    xor (xor (deviceBit q d u a) (deviceBit q d v (a ◇ a))) (deviceBit q d w a) = false

variable {u v w x y z d e t : Term} {q : Reader} {F : Pattern}

theorem device_bit (hq : Respects q) (d u x : Term) :
    deviceBit q d u x = bit q u (act d x) := by
  rw [deviceBit, law, law, act_mark, hq _ _ (.pair (acted_mirror d x) (.refl u))]
  rfl

theorem device_input (hq : Respects q) (d : Term) (hu : u ≃ₛ v) (hx : SameTest x y) :
    deviceBit q d u x = deviceBit q d v y := by
  rw [device_bit hq, device_bit hq]
  apply bit_same hq hu
  rcases hx with k|k
  · exact .inl (change_data d k)
  · exact .inr ((change_data d k).trans (must_reverse (lawful d) _))

theorem device_neutral (hq : Respects q) (d u : Term) (hx : x ≃ₛ c) :
    deviceBit q d u x = false := by
  rw [device_bit hq]
  exact bit_trivial hq ((change_data d hx).trans (act_neutral _))

theorem device_mirror (q : Reader) (d u x : Term) :
    deviceBit q (mirror d) u x = deviceBit q d u x := by
  rw [deviceBit, deviceBit, reverse_twice, Bool.xor_comm]

theorem reference_allows (F : Pattern) :
    Possible a c a (a ◇ a) F ↔ Allows (layout c a (a ◇ a)) F := by
  constructor
  · rintro ⟨f, hf, data⟩
    refine ⟨f, hf, fun i x => ?_⟩
    rw [data, recorded, device_bit hf]
    rfl
  · rintro ⟨f, hf, data⟩
    refine ⟨f, hf, fun i x => ?_⟩
    rw [data, recorded, device_bit hf]
    rfl

theorem reference_identity : Universal c a (a ◇ a) a (a ◇ a) a := by
  apply inputs_universal
  exact ⟨.inr (by rw [normal_iff]; decide), .inr (by rw [normal_iff]; decide),
    .inr (by rw [normal_iff]; decide)⟩

theorem necessary_trial (same : MatchesReference d u v w) : EvenTrial d u v w := by
  intro f hf
  have ok : Possible d u v w (recorded f d u v w) := ⟨f, hf, fun _ _ => rfl⟩
  obtain ⟨g, hg, rows⟩ := (reference_allows _).mp ((same _).mp ok)
  change xor (xor (recorded f d u v w .first a) (recorded f d u v w .second (a ◇ a)))
    (recorded f d u v w .third a) = false
  rw [rows, rows, rows]
  exact reference_identity g hg

theorem substituted_trial (d u v w : Term) :
    EvenTrial d u v w ↔ Universal u v w d (d ◇ d) d := by
  have eq (f : Reader) (hf : Respects f) :
      xor (xor (deviceBit f d u a) (deviceBit f d v (a ◇ a))) (deviceBit f d w a) =
      parity f u v w d (d ◇ d) d := by
    rw [device_bit hf, device_bit hf, device_bit hf, act_mark]
    have h := join_data d a a
    rw [act_mark] at h
    rw [bit_congr hf (.refl v) h]
    rfl
  exact ⟨fun h f hf => (eq f hf).symm.trans (h f hf),
    fun h f hf => (eq f hf).trans (h f hf)⟩

theorem advance_sign (h : SameTest d (gap u v)) :
    v ≃ₛ u ◇ d ∨ v ≃ₛ u ◇ mirror d := by
  rcases h with k|k
  · have r : gap v u ≃ₛ mirror d := (gap_reverse u v).symm.trans (mirror_congr k.symm)
    exact .inr ((difference v u).symm.trans (.pair (.refl _) r))
  · have r : gap v u ≃ₛ d := (gap_reverse u v).symm.trans k.symm
    exact .inl ((difference v u).symm.trans (.pair (.refl _) r))

theorem trial_progression (hd : ¬ d ≃ₛ c) (three : Three u v w) (trial : EvenTrial d u v w) :
    Progression d u v w := by
  have n : Nonloops d (d ◇ d) d :=
    ⟨hd, fun h => hd ((double_cancel d c).mp (h.trans cc.symm)), hd⟩
  have names := (inputs_iff three n).mp ((substituted_trial _ _ _ _).mp trial)
  rcases advance_sign names.2.2 with hv|hv <;> rcases advance_sign names.1 with hw|hw
  · exact ⟨d, .inl (.refl _), hv, hw.trans (.pair hv (.refl _))⟩
  · exact False.elim (three.2.1 ((hw.trans (.pair hv (.refl _))).trans (undo_common u d)).symm)
  · exact False.elim (three.2.1 ((hw.trans (.pair hv (.refl _))).trans (place u d)).symm)
  · exact ⟨mirror d, .inr (.refl _), hv, hw.trans (.pair hv (.refl _))⟩

/-- The image of an object under the new coefficient and the initial setting. -/
def embedAt (e u x : Term) : Term := act e x ◇ u

theorem embed_ok (e u : Term) : Respects (fun x => normal (embedAt e u x)) :=
  fun _ _ h => (normal_iff _ _).mp (.pair (change_data e h) (.refl u))

theorem embed_faithful (he : ¬ e ≃ₛ c) (u x y : Term) :
    embedAt e u x ≃ₛ embedAt e u y ↔ x ≃ₛ y :=
  ⟨fun h => (faithful e he x y).mp (cancel h),
    fun h => .pair (change_data e h) (.refl u)⟩

def pullReader (e u : Term) (q : Reader) : Reader := fun x => q (embedAt e u x)

theorem pull_ok (e u : Term) (hq : Respects q) : Respects (pullReader e u q) :=
  fun _ _ h => hq _ _ (.pair (change_data _ h) (.refl _))

/-- Check the article's finite list of possible normal forms of a preimage.
    A point outside the image receives false. -/
def liftReader (e u : Term) (q : Reader) : Reader := fun y =>
  let t := normal (y ◇ mirror u)
  (candidates t).any fun p => decide (traceShape (normal e) p = t) && q (showForm p)

theorem lift_ok (e u : Term) (q : Reader) : Respects (liftReader e u q) := by
  intro x y k
  unfold liftReader
  rw [(normal_iff _ _).mp (Eqv.pair k (.refl (mirror u)))]

theorem lift_lit (e u y : Term) (q : Reader) :
    liftReader e u q y = true ↔
      ∃ p ∈ candidates (normal (y ◇ mirror u)),
        traceShape (normal e) p = normal (y ◇ mirror u) ∧ q (showForm p) = true := by
  simp only [liftReader, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem outside_dark (e u y : Term) (q : Reader) (h : ¬ ∃ x, embedAt e u x ≃ₛ y) :
    liftReader e u q y = false := by
  apply (Bool.not_eq_true _).mp
  intro lit
  obtain ⟨p, _, shape, _⟩ := (lift_lit _ _ _ _).mp lit
  have k : act e (showForm p) ≃ₛ y ◇ mirror u := by
    rw [normal_iff, trace_correct, normal_show, shape]
  exact h ⟨_, (Eqv.pair k (.refl u)).trans (place y u)⟩

theorem lift_embedded (he : ¬ e ≃ₛ c) (hq : Respects q) (u x : Term) :
    liftReader e u q (embedAt e u x) = q x := by
  apply Bool.eq_iff_iff.mpr
  rw [lift_lit, embedAt, (normal_iff _ _).mp (undo_common (act e x) u), trace_correct]
  have equal (p : Form) (shape : traceShape (normal e) p = traceShape (normal e) (normal x)) :
      q (showForm p) = q x := by
    apply hq
    apply (faithful _ he _ _).mp
    rw [normal_iff, trace_correct, trace_correct, normal_show, shape]
  constructor
  · rintro ⟨p, _, shape, lit⟩
    exact (equal p shape).symm.trans lit
  · intro lit
    obtain ⟨p, hp, shape⟩ := matching_candidate (normal e) (normal x)
    exact ⟨p, hp, shape, (equal p shape).trans lit⟩

theorem recover_reader (he : ¬ e ≃ₛ c) (hq : Respects q) (u : Term) :
    pullReader e u (liftReader e u q) = q :=
  funext (lift_embedded he hq u)

theorem chosen_nonneutral (hd : ¬ d ≃ₛ c) (h : SameTest e d) : ¬ e ≃ₛ c := by
  intro bad
  apply hd
  rcases h with f|f
  · exact f.symm.trans bad
  · have k := mirror_congr (f.symm.trans bad)
    rw [reverse_twice] at k
    exact k

theorem layout_image (hv : v ≃ₛ u ◇ e) (hw : w ≃ₛ u ◇ e ◇ e) (i : Slot) :
    embedAt e u (layout c a (a ◇ a) i) ≃ₛ layout u v w i := by
  cases i with
  | first => exact (Eqv.pair (act_neutral e) (.refl u)).trans (first_neutral u)
  | second =>
    change act e a ◇ u ≃ₛ v
    rw [act_mark]
    exact (Eqv.swap _ _).trans hv.symm
  | third =>
    have h := join_data e a a
    rw [act_mark] at h
    exact (Eqv.pair h (.refl u)).trans
      ((Eqv.swap _ _).trans ((Eqv.assoc _ _ _).symm.trans hw.symm))

theorem image_input (e u z x : Term) :
    embedAt e u (x ◇ z) ≃ₛ act e x ◇ embedAt e u z :=
  (Eqv.pair (join_data _ _ _) (.refl u)).trans (.assoc _ _ _)

theorem transferred_bit (hq : Respects q) (he : SameTest e d)
    (atRow : embedAt e u z ≃ₛ t) (x : Term) :
    bit (pullReader e u q) z x = deviceBit q d t x := by
  have hx : SameTest (act e x) (act d x) := by
    rcases he with h|h
    · exact .inl (change_code h x)
    · exact .inr ((change_code h x).trans (acted_mirror _ _))
  rw [device_bit hq, ← bit_same hq atRow hx, bit, pullReader, pullReader,
    hq _ _ (image_input e u z x), hq _ _ (image_input e u z (mirror x)),
    hq _ _ (.pair (must_reverse (lawful e) x) (.refl _))]
  rfl

theorem progression_suffices (hd : ¬ d ≃ₛ c) (h : Progression d u v w) :
    MatchesReference d u v w := by
  obtain ⟨e, he, hv, hw⟩ := h
  have ne := chosen_nonneutral hd he
  intro F
  rw [reference_allows]
  constructor
  · rintro ⟨f, hf, rows⟩
    refine ⟨pullReader e u f, pull_ok _ _ hf, fun i x => ?_⟩
    exact (rows i x).trans (transferred_bit hf he (layout_image hv hw i) x).symm
  · rintro ⟨f, hf, rows⟩
    refine ⟨liftReader e u f, lift_ok _ _ _, fun i x => ?_⟩
    have transfer := transferred_bit (lift_ok e u f) he (layout_image hv hw i) x
    rw [recover_reader ne hf] at transfer
    exact (rows i x).trans transfer

theorem device_iff (hd : ¬ d ≃ₛ c) (three : Three u v w) :
    MatchesReference d u v w ↔ Progression d u v w :=
  ⟨fun h => trial_progression hd three (necessary_trial h), progression_suffices hd⟩

theorem trial_iff (hd : ¬ d ≃ₛ c) (three : Three u v w) :
    EvenTrial d u v w ↔ MatchesReference d u v w :=
  ⟨fun h => progression_suffices hd (trial_progression hd three h), necessary_trial⟩

theorem no_neutral_step (he : ¬ e ≃ₛ c) (u : Term) : ¬ u ≃ₛ u ◇ e :=
  fun h => he (cancel ((Eqv.swap _ _).trans (h.symm.trans (first_neutral u).symm)))

theorem any_step (hd : ¬ d ≃ₛ c) (he : SameTest e d) (u : Term) :
    Three u (u ◇ e) (u ◇ e ◇ e) ∧ MatchesReference d u (u ◇ e) (u ◇ e ◇ e) := by
  have ne := chosen_nonneutral hd he
  have doubled : ¬ e ◇ e ≃ₛ c := fun h => ne ((double_cancel _ _).mp (h.trans cc.symm))
  exact ⟨⟨no_neutral_step ne u, fun h => no_neutral_step doubled u (h.trans (.assoc _ _ _)),
      no_neutral_step ne (u ◇ e)⟩,
    progression_suffices hd ⟨e, he, .refl _, .refl _⟩⟩

/- Unit and independent adjacency information. -/
def Letter (d : Term) : Prop := d ≃ₛ a ∨ d ≃ₛ b

def HasUnit (d : Term) : Prop := ∃ p, UnitAt (law d) p

theorem unit_letter (d : Term) : HasUnit d ↔ Letter d := by
  rw [HasUnit, unital (bilinear d), coefficient_iff (bilinear d) (bilinear a),
    coefficient_iff (bilinear d) (bilinear b), observe_mark, observe_mark, observe_mark]
  rfl

theorem letter_equiv (h : x ≃ₛ y) : Letter x ↔ Letter y :=
  ⟨fun k => k.imp (fun e => h.symm.trans e) (fun e => h.symm.trans e),
    fun k => k.imp (fun e => h.trans e) (fun e => h.trans e)⟩

theorem letter_mirror (d : Term) : Letter (mirror d) ↔ Letter d := by
  have flip (z : Term) : Letter z → Letter (mirror z) := by
    rintro (h|h)
    · exact .inr (mirror_congr h)
    · exact .inl (mirror_congr h)
  refine ⟨fun h => ?_, flip _⟩
  have k := flip _ h
  rw [reverse_twice] at k
  exact k

theorem letter_chosen (he : SameTest e d) : Letter e ↔ Letter d := by
  rcases he with k|k
  · exact letter_equiv k
  · exact (letter_equiv k).trans (letter_mirror _)

theorem neighbouring_step (h : v ≃ₛ u ◇ e) : Adjacent u v ↔ Letter e := by
  have k : v ◇ mirror u ≃ₛ e :=
    (Eqv.pair (h.trans (.swap _ _)) (.refl _)).trans (undo_common _ _)
  exact (near _ _).trans (letter_equiv k)

theorem double_not_letter (e : Term) : ¬ Letter (e ◇ e) := by
  have impossible (x : Term) : ¬ x ◇ x ≃ₛ a := by
    intro h
    have bad : Letter (a ◇ a) := ((build_mark (a ◇ a) x).mp h).imp And.left And.left
    rw [Letter, normal_iff, normal_iff] at bad
    revert bad
    decide
  rintro (h|h)
  · exact impossible _ h
  · exact impossible (mirror e) (mirror_congr h)

theorem adjacency_constraints (matchRef : MatchesReference d u v w)
    (hd : ¬ d ≃ₛ c) (three : Three u v w) :
    (Adjacent u v ↔ Letter d) ∧ (Adjacent v w ↔ Letter d) ∧ ¬ Adjacent u w := by
  obtain ⟨e, he, hv, hw⟩ := (device_iff hd three).mp matchRef
  have hw' : w ≃ₛ v ◇ e := hw.trans (.pair hv.symm (.refl _))
  exact ⟨(neighbouring_step hv).trans (letter_chosen he),
    (neighbouring_step hw').trans (letter_chosen he),
    fun h => double_not_letter e ((neighbouring_step (hw.trans (.assoc _ _ _))).mp h)⟩

theorem neighbouring_units (matchRef : MatchesReference d u v w)
    (hd : ¬ d ≃ₛ c) (three : Three u v w) :
    (Adjacent u v ∨ Adjacent v w ∨ Adjacent u w) ↔ HasUnit d ∧ HasUnit (mirror d) := by
  obtain ⟨left, right, outer⟩ := adjacency_constraints matchRef hd three
  rw [left, right, unit_letter, unit_letter, letter_mirror]
  simp only [outer, or_false, or_self, and_self]

theorem hidden_unit :
    Three c a (a ◇ a) ∧ Three c (a ◇ a) ((a ◇ a) ◇ (a ◇ a)) ∧
    MatchesReference (a ◇ a) c (a ◇ a) ((a ◇ a) ◇ (a ◇ a)) ∧
    HasUnit a ∧ HasUnit b ∧ ¬ HasUnit (a ◇ a) ∧ ¬ HasUnit (b ◇ b) := by
  have ne : ¬ a ◇ a ≃ₛ c := by rw [normal_iff]; decide
  have three₁ : Three c a (a ◇ a) := by simp only [Three, normal_iff]; decide
  have three₂ : Three c (a ◇ a) ((a ◇ a) ◇ (a ◇ a)) := by
    simp only [Three, normal_iff]
    decide
  have prog : Progression (a ◇ a) c (a ◇ a) ((a ◇ a) ◇ (a ◇ a)) :=
    ⟨a ◇ a, .inl (.refl _), (first_neutral _).symm,
      .pair (first_neutral _).symm (.refl _)⟩
  exact ⟨three₁, three₂, progression_suffices ne prog,
    ⟨a, two_units.1⟩, ⟨b, two_units.2.1⟩,
    fun h => double_not_letter a ((unit_letter _).mp h),
    fun h => double_not_letter b ((unit_letter _).mp h)⟩

theorem changed_coefficient :
    Respects (point (a ◇ a)) ∧
    deviceBit (point (a ◇ a)) (a ◇ a) c a = true ∧
    deviceBit (point (a ◇ a)) (a ◇ a) a (a ◇ a) = false ∧
    deviceBit (point (a ◇ a)) (a ◇ a) (a ◇ a) a = false ∧
    ¬ MatchesReference (a ◇ a) c a (a ◇ a) := by
  refine ⟨point_ok _, by decide, by decide, by decide, ?_⟩
  intro same
  have bad := necessary_trial same (point (a ◇ a)) (point_ok _)
  revert bad
  decide

end Splitting.Marks
