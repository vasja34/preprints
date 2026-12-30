import Splitting.Syntax

namespace Splitting.Logic
open Splitting Splitting.Term Splitting.Marks Splitting.Panels

abbrev Profile (n : Nat) := Fin n → Prop
abbrev Questions (n : Nat) := Fin n → (Σ k, Matrix k)

variable {n B : Nat} {S : Term → Prop} {d : Term} {Q : Questions n}
variable {L : List (Profile n)}

/-- Questions share their world. Each sentence binds its own tuple. -/
def answers (Q : Questions n) (d : Term) : Profile n := fun i => SomeAt d (Q i).2

def ProfilesOf (S : Term → Prop) (Q : Questions n) (u : Profile n) : Prop :=
  ∃ d, S d ∧ answers Q d = u

def Listed (L : List (Profile n)) (u : Profile n) : Prop := u ∈ L

def LeastProfile (P : Profile n → Prop) : Prop :=
  ∃ u, P u ∧ ∀ v, P v → ∀ i, u i → v i

def GreatestProfile (P : Profile n → Prop) : Prop :=
  ∃ u, P u ∧ ∀ v, P v → ∀ i, v i → u i

/-- The numerical description is a premise in the converse. The structural
    proof of the least profile uses only closure under nonneutral multiples. -/
def Threshold (S : Term → Prop) (B : Nat) : Prop :=
  ∀ d, S d ↔ B ≤ (weight d).natAbs

/-- Whenever some world answers no to the next question, move to a common
    multiple. All previously obtained negative answers persist. -/
theorem force_intersection (hs : Live S) (up : Upper S) (inh : ∃ d, S d)
    (Q : Questions n) (I : List (Fin n)) :
    ∃ d, S d ∧ ∀ i ∈ I, answers Q d i → ∀ e, S e → answers Q e i := by
  induction I with
  | nil =>
    obtain ⟨d, sd⟩ := inh
    exact ⟨d, sd, fun _ hi => False.elim (List.not_mem_nil hi)⟩
  | cons i I ih =>
    obtain ⟨d, sd, past⟩ := ih
    by_cases common : ∀ e, S e → answers Q e i
    · refine ⟨d, sd, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|inI
      · exact fun _ => common
      · exact past j inI
    · have witness : ∃ e, S e ∧ ¬ answers Q e i := by
        apply Classical.byContradiction
        intro missing
        exact common (fun e se => Classical.byContradiction (fun no => missing ⟨e, se, no⟩))
      obtain ⟨e, se, no⟩ := witness
      have nz := act_nonzero (hs d sd) (hs e se)
      have de : Fits d (act d e) := ⟨e, .refl _⟩
      have ed : Fits e (act d e) := ⟨d, interchange _ _⟩
      refine ⟨act d e, up d sd _ nz de, ?_⟩
      intro j hj yes
      rcases List.mem_cons.mp hj with rfl|inI
      · exact False.elim (no (some_down nz ed _ yes))
      · exact past j inI (some_down nz de _ yes)

theorem least_realized (hs : Live S) (up : Upper S) (inh : ∃ d, S d)
    (Q : Questions n) : LeastProfile (ProfilesOf S Q) := by
  obtain ⟨d, sd, least⟩ := force_intersection hs up inh Q (List.finRange n)
  refine ⟨answers Q d, ⟨d, sd, rfl⟩, ?_⟩
  rintro _ ⟨e, se, rfl⟩ i yes
  exact least i (List.mem_finRange i) yes e se

theorem greatest_realized (hs : Live S) (unit : S a) (Q : Questions n) :
    GreatestProfile (ProfilesOf S Q) := by
  refine ⟨answers Q a, ⟨a, unit, rfl⟩, ?_⟩
  rintro _ ⟨d, sd, rfl⟩ i yes
  exact some_down (hs d sd) ⟨d, .refl _⟩ (Q i).2 yes

theorem anonymous_extrema {I : Type} {A : I → Term} (hd : ¬ d ≃ₛ c)
    (ha : Separate A) (Q : Questions n) :
    LeastProfile (ProfilesOf (Admissible d A) Q) ∧
    (Admissible d A a → GreatestProfile (ProfilesOf (Admissible d A) Q)) := by
  have hs : Live (Admissible d A) := fun _ h => h.1
  exact ⟨least_realized hs (admissible_upper d A) (admissible_inhabited hd ha) Q,
    fun unit => greatest_realized hs unit Q⟩

theorem threshold_live (bound : Threshold S B) (pos : 0 < B) : Live S := by
  intro d sd
  exact (live_weight d).mpr (Int.natAbs_pos.mp (Nat.lt_of_lt_of_le pos ((bound d).mp sd)))

theorem threshold_upper (bound : Threshold S B) : Upper S := by
  intro d sd e he de
  have dvd := Int.natAbs_dvd_natAbs.mpr ((fits_weight d e).mp de)
  have pos := Int.natAbs_pos.mpr ((live_weight e).mp he)
  exact (bound e).mpr (Nat.le_trans ((bound d).mp sd) (Nat.le_of_dvd pos dvd))

def positiveTag (m : Nat) := showForm (readInt (m : Int))

theorem tag_count (m : Nat) : (weight (positiveTag m)).natAbs = m := by
  rw [positiveTag, weight_onto]
  rfl

theorem tag_admitted (bound : Threshold S B) {m : Nat} (large : B ≤ m) :
    S (positiveTag m) :=
  (bound _).mpr ((tag_count m).symm ▸ large)

theorem threshold_extrema (bound : Threshold S B) (pos : 0 < B) (Q : Questions n) :
    LeastProfile (ProfilesOf S Q) ∧ (B = 1 → GreatestProfile (ProfilesOf S Q)) := by
  have hs := threshold_live bound pos
  refine ⟨least_realized hs (threshold_upper bound) ⟨_, tag_admitted bound (Nat.le_refl B)⟩ Q, ?_⟩
  intro one
  exact greatest_realized hs ((bound a).mpr (by rw [one]; exact Nat.le_refl 1)) Q

abbrev Labelled (n : Nat) := Profile n × Nat

variable {K : List (Labelled n)}

/-- Each listed profile has a length above both lower bounds. A nonunit
    length can divide at most one of the designated lengths. -/
structure CodeTable (B : Nat) (L : List (Profile n)) (K : List (Labelled n)) : Prop where
  large : ∀ t ∈ K, B ≤ t.2 ∧ 1 < t.2
  covers : ∀ v, v ∈ L ↔ ∃ t ∈ K, t.1 = v
  unique : ∀ m : Nat, 1 < m → ∀ t ∈ K, ∀ u ∈ K, m ∣ t.2 → m ∣ u.2 → t = u

theorem next_separate {m w v : Nat} (big : 1 < m) (old : v ∣ w)
    (hit : m ∣ v) (extra : m ∣ w+1) : False := by
  have one := Nat.dvd_one.mp ((Nat.dvd_add_iff_right (Nat.dvd_trans hit old)).mpr extra)
  omega

theorem build_codes (B : Nat) (L : List (Profile n)) :
    ∃ K : List (Labelled n), CodeTable B L K ∧
      ∃ w : Nat, B ≤ w ∧ 0 < w ∧ ∀ t ∈ K, t.2 ∣ w := by
  induction L with
  | nil =>
    refine ⟨[], ⟨?_, ?_, ?_⟩, B+1, Nat.le_succ _, Nat.succ_pos _, ?_⟩ <;> simp
  | cons v L ih =>
    obtain ⟨K, code, w, bound, pos, common⟩ := ih
    let t : Labelled n := (v, w+1)
    refine ⟨t :: K, ⟨?_, ?_, ?_⟩, w * (w+1),
      Nat.le_trans bound (Nat.le_mul_of_pos_right w (Nat.succ_pos _)),
      Nat.mul_pos pos (Nat.succ_pos _), ?_⟩
    · rw [List.forall_mem_cons]
      exact ⟨⟨Nat.le.step bound, Nat.succ_lt_succ pos⟩, code.large⟩
    · intro p
      rw [List.mem_cons, code.covers]
      constructor
      · rintro (rfl|⟨u, mem, rfl⟩)
        · exact ⟨t, List.mem_cons_self .., rfl⟩
        · exact ⟨u, List.mem_cons_of_mem _ mem, rfl⟩
      · rintro ⟨u, mem, rfl⟩
        rcases List.mem_cons.mp mem with rfl|mem
        · exact .inl rfl
        · exact .inr ⟨u, mem, rfl⟩
    · intro m big p hp q hq mp mq
      rcases List.mem_cons.mp hp with first|hp <;> rcases List.mem_cons.mp hq with second|hq
      · exact first.trans second.symm
      · exact False.elim (next_separate big (common _ hq) mq (first ▸ mp : m ∣ t.2))
      · exact False.elim (next_separate big (common _ hp) mp (second ▸ mq : m ∣ t.2))
      · exact code.unique m big p hp q hq mp mq
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact Nat.dvd_mul_left ..
      · exact Nat.dvd_trans (common p hp) (Nat.dvd_mul_right ..)

theorem tag_test (d : Term) (m : Nat) (gt : 1 < m) :
    SomeAt d (scalarMatrix (positiveTag m)) ↔ (weight d).natAbs ∣ m := by
  have active : ¬ positiveTag m ≃ₛ c :=
    (live_weight _).mpr (Int.natAbs_pos.mp ((tag_count m).symm ▸ Nat.lt_trans (by decide) gt))
  rw [principal_test active, fits_weight, ← Int.natAbs_dvd_natAbs, tag_count]

/-- The digit at one question is true precisely at the least profile's
    fixed yes positions or when a selected divisor test succeeds. -/
def Digit (low : Profile n) (K : List (Labelled n)) (m : Nat) (i : Fin n) : Prop :=
  low i ∨ ∃ t ∈ K, t.1 i ∧ m ∣ t.2

theorem digit_formula (low : Profile n) (i : Fin n) (K : List (Labelled n))
    (large : ∀ t ∈ K, 1 < t.2) :
    ∃ p : Matrix 1, ∀ d, SomeAt d p ↔ Digit low K (weight d).natAbs i := by
  induction K with
  | nil =>
    by_cases yes : low i
    · refine ⟨.eqn .zero .zero, fun d => ?_⟩
      exact iff_of_true ⟨fun _ => c, .refl c⟩ (.inl yes)
    · refine ⟨.neg (.eqn .zero .zero), fun d => ?_⟩
      refine iff_of_false (fun ⟨_, no⟩ => no (.refl c)) ?_
      rintro (h|⟨_, mem, _⟩)
      · exact yes h
      · exact List.not_mem_nil mem
  | cons t K ih =>
    obtain ⟨pos, rest⟩ := List.forall_mem_cons.mp large
    obtain ⟨p, ok⟩ := ih rest
    by_cases on : t.1 i
    · refine ⟨.either (scalarMatrix (positiveTag t.2)) p, fun d => ?_⟩
      rw [some_either, tag_test _ _ pos, ok]
      constructor
      · rintro (hit | base | ⟨u, mem, yes⟩)
        · exact .inr ⟨t, List.mem_cons_self .., on, hit⟩
        · exact .inl base
        · exact .inr ⟨u, List.mem_cons_of_mem _ mem, yes⟩
      · rintro (base | ⟨u, mem, yes, hit⟩)
        · exact .inr (.inl base)
        rcases List.mem_cons.mp mem with rfl|mem
        · exact .inl hit
        · exact .inr (.inr ⟨u, mem, yes, hit⟩)
    · refine ⟨p, fun d => ?_⟩
      rw [ok]
      constructor
      · rintro (base | ⟨u, mem, yes⟩)
        · exact .inl base
        · exact .inr ⟨u, List.mem_cons_of_mem _ mem, yes⟩
      · rintro (base | ⟨u, mem, yes, hit⟩)
        · exact .inl base
        rcases List.mem_cons.mp mem with rfl|mem
        · exact False.elim (on yes)
        · exact .inr ⟨u, mem, yes, hit⟩

theorem digit_at_label (table : CodeTable B L K) (low : Profile n)
    (least : ∀ u ∈ L, ∀ i, low i → u i)
    {m : Nat} (big : 1 < m) (t : Labelled n) (mem : t ∈ K) (fit : m ∣ t.2) :
    Digit low K m = t.1 := by
  funext i
  apply propext
  constructor
  · rintro (base|⟨u, hu, yes, hit⟩)
    · exact least _ ((table.covers _).mpr ⟨t, mem, rfl⟩) i base
    · have same := table.unique m big u hu t mem hit fit
      exact same ▸ yes
  · exact fun yes => .inr ⟨t, mem, yes, fit⟩

theorem digit_at_one (table : CodeTable B L K) (low high : Profile n)
    (bottom : low ∈ L) (top : high ∈ L) (greatest : ∀ u ∈ L, ∀ i, u i → high i) :
    Digit low K 1 = high := by
  funext i
  apply propext
  constructor
  · rintro (base|⟨u, hu, yes, _⟩)
    · exact greatest _ bottom i base
    · exact greatest _ ((table.covers _).mpr ⟨u, hu, rfl⟩) i yes
  · intro yes
    obtain ⟨t, ht, rfl⟩ := (table.covers high).mp top
    exact .inr ⟨t, ht, yes, Nat.one_dvd _⟩

theorem digit_unassigned (low : Profile n) {m : Nat}
    (none : ¬ ∃ t ∈ K, m ∣ t.2) :
    Digit low K m = low := by
  funext i
  apply propext
  exact ⟨fun h => h.elim id (fun ⟨t, mem, _, ht⟩ => False.elim (none ⟨t, mem, ht⟩)),
    Or.inl⟩

def unary (F : Fin n → Matrix 1) : Questions n := fun i => ⟨1, F i⟩

/-- The list may contain duplicates. The construction labels every entry,
    including the least, so a separate unused length is unnecessary. -/
theorem realize_profiles (bound : Threshold S B) (pos : 0 < B)
    (base : LeastProfile (Listed L)) (cap : B = 1 → GreatestProfile (Listed L)) :
    ∃ F : Fin n → Matrix 1, ProfilesOf S (unary F) = Listed L := by
  obtain ⟨low, bottom, least⟩ := base
  obtain ⟨K, table, _⟩ := build_codes B L
  have provide (i : Fin n) := digit_formula low i K (fun t ht => (table.large t ht).2)
  obtain ⟨F, works⟩ := Classical.axiomOfChoice provide
  have all (d : Term) : answers (unary F) d = Digit low K (weight d).natAbs :=
    funext (fun i => propext (works i d))
  refine ⟨F, ?_⟩
  funext v
  apply propext
  constructor
  · rintro ⟨d, sd, rfl⟩
    rw [all]
    have large := (bound d).mp sd
    by_cases one : (weight d).natAbs = 1
    · obtain ⟨high, highmem, greatest⟩ := cap (by omega)
      rw [one, digit_at_one table low high bottom highmem greatest]
      exact highmem
    · by_cases coded : ∃ t ∈ K, (weight d).natAbs ∣ t.2
      · obtain ⟨t, mem, hit⟩ := coded
        rw [digit_at_label table low least (by omega) t mem hit]
        exact (table.covers _).mpr ⟨t, mem, rfl⟩
      · rw [digit_unassigned low coded]
        exact bottom
  · intro mem
    obtain ⟨t, ht, rfl⟩ := (table.covers _).mp mem
    obtain ⟨lower, big⟩ := table.large t ht
    refine ⟨positiveTag t.2, tag_admitted bound lower, ?_⟩
    rw [all, tag_count, digit_at_label table low least big t ht (Nat.dvd_refl _)]

/-- Exact classification for arbitrary finite arities in the input list.
    The reverse direction always uses unary formulas. -/
theorem profiles_iff (bound : Threshold S B) (pos : 0 < B) (L : List (Profile n)) :
    (∃ Q : Questions n, ProfilesOf S Q = Listed L) ↔
    LeastProfile (Listed L) ∧ (B = 1 → GreatestProfile (Listed L)) := by
  constructor
  · rintro ⟨Q, same⟩
    rw [← same]
    exact threshold_extrema bound pos Q
  · rintro ⟨base, cap⟩
    obtain ⟨F, works⟩ := realize_profiles bound pos base cap
    exact ⟨unary F, works⟩

theorem unary_profiles_iff (bound : Threshold S B) (pos : 0 < B)
    (L : List (Profile n)) :
    (∃ F : Fin n → Matrix 1, ProfilesOf S (unary F) = Listed L) ↔
    LeastProfile (Listed L) ∧ (B = 1 → GreatestProfile (Listed L)) :=
  ⟨fun ⟨F, same⟩ => (profiles_iff bound pos L).mp ⟨unary F, same⟩,
    fun ⟨base, cap⟩ => realize_profiles bound pos base cap⟩

/-- This specialization displays the sole realization premise concerning
    the initial family. The supplied bound is for signed coefficient images
    in either direction and across all admissible hidden settings. -/
theorem anonymous_profiles_iff {I : Type} {A : I → Term}
    (bound : Threshold (Admissible d A) B) (pos : 0 < B) (L : List (Profile n)) :
    (∃ Q : Questions n, ProfilesOf (Admissible d A) Q = Listed L) ↔
    LeastProfile (Listed L) ∧ (B = 1 → GreatestProfile (Listed L)) :=
  profiles_iff bound pos L

end Splitting.Logic
