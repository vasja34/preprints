import Splitting.Laws

namespace Splitting.Logic
open Splitting Splitting.Term Splitting.Marks Splitting.Panels Splitting.Identities

variable {n : Nat} {d e h t : Term} {S T : Term → Prop}

/-- Only a coefficient restriction. No hypothesis on settings. -/
def Live (S : Term → Prop) : Prop := ∀ d, S d → ¬ d ≃ₛ c

def PossibleIn (S L : Term → Prop) : Prop := ∃ d, S d ∧ L d

def ForcedIn (S L : Term → Prop) : Prop := ∀ d, S d → L d

def DownCover (S T : Term → Prop) : Prop := ∀ e, S e → ∃ d, T d ∧ Fits d e

def UpCover (S T : Term → Prop) : Prop := ∀ e, S e → ∃ d, T d ∧ Fits e d

def MaySome (S T : Term → Prop) : Prop :=
  ∀ n, ∀ p : Matrix n, PossibleIn S (fun d => SomeAt d p) →
    PossibleIn T (fun d => SomeAt d p)

def MustSome (S T : Term → Prop) : Prop :=
  ∀ n, ∀ p : Matrix n, ForcedIn S (fun d => SomeAt d p) →
    ForcedIn T (fun d => SomeAt d p)

def MayAll (S T : Term → Prop) : Prop :=
  ∀ n, ∀ p : Matrix n, PossibleIn S (fun d => AllAt d p) →
    PossibleIn T (fun d => AllAt d p)

def MustAll (S T : Term → Prop) : Prop :=
  ∀ n, ∀ p : Matrix n, ForcedIn S (fun d => AllAt d p) →
    ForcedIn T (fun d => AllAt d p)

theorem all_not (p : Matrix n) (d : Term) :
    AllAt d (.neg p) ↔ ¬ SomeAt d p :=
  ⟨fun all ⟨X, ok⟩ => all X ok, fun no X ok => no ⟨X, ok⟩⟩

theorem may_some_iff (hs : Live S) (T : Term → Prop) :
    MaySome S T ↔ DownCover S T := by
  constructor
  · intro transfer e se
    have he := hs e se
    obtain ⟨d, td, ok⟩ := transfer 1 (scalarMatrix e)
      ⟨e, se, (principal_test he e).mpr (fits_refl e)⟩
    exact ⟨d, td, (principal_test he d).mp ok⟩
  · rintro cover n p ⟨e, se, ok⟩
    obtain ⟨d, td, de⟩ := cover e se
    exact ⟨d, td, some_down (hs e se) de p ok⟩

theorem must_all_iff (ht : Live T) (S : Term → Prop) :
    MustAll S T ↔ DownCover T S := by
  constructor
  · intro transfer e te
    have he := ht e te
    apply Classical.byContradiction
    intro missing
    have allS : ForcedIn S (fun d => AllAt d (.neg (scalarMatrix e))) := by
      intro d sd
      exact (all_not _ _).mpr (fun ok => missing ⟨d, sd, (principal_test he d).mp ok⟩)
    exact (all_not _ _).mp (transfer 1 _ allS e te) ((principal_test he e).mpr (fits_refl e))
  · intro cover n p all e te
    obtain ⟨d, sd, de⟩ := cover e te
    exact all_up (ht e te) de p (all d sd)

theorem must_some_of_cover (hs : Live S) (cover : UpCover T S) :
    MustSome S T := by
  intro n p all e te
  obtain ⟨d, sd, ed⟩ := cover e te
  exact some_down (hs d sd) ed p (all d sd)

theorem may_all_of_cover (ht : Live T) (cover : UpCover S T) :
    MayAll S T := by
  rintro n p ⟨e, se, all⟩
  obtain ⟨d, td, ed⟩ := cover e se
  exact ⟨d, td, all_up (ht d td) ed p all⟩

/-- This necessity argument needs a finite law for each excluded upper cone.
    The premise explicitly supplies it on all nonneutral products. -/
theorem must_some_iff (barrier : Barrier) (hs : Live S) (ht : Live T) :
    MustSome S T ↔ UpCover T S := by
  refine ⟨?_, must_some_of_cover hs⟩
  intro transfer e te
  have he := ht e te
  obtain ⟨p, test⟩ := barrier e he
  apply Classical.byContradiction
  intro missing
  have allS : ForcedIn S (fun d => SomeAt d p) := by
    intro d sd
    exact (test d (hs d sd)).mpr (fun ed => missing ⟨d, sd, ed⟩)
  exact (test e he).mp (transfer 2 p allS e te) (fits_refl e)

theorem may_all_iff (barrier : Barrier) (hs : Live S) (ht : Live T) :
    MayAll S T ↔ UpCover S T := by
  refine ⟨?_, may_all_of_cover ht⟩
  intro transfer e se
  have he := hs e se
  obtain ⟨p, test⟩ := barrier e he
  have yes := (all_not p e).mpr (fun ok => (test e he).mp ok (fits_refl e))
  obtain ⟨d, td, ok⟩ := transfer 2 (.neg p) ⟨e, se, yes⟩
  exact ⟨d, td, Classical.byContradiction
    (fun no => (all_not p d).mp ok ((test d (ht d td)).mpr no))⟩

/-- A single finite formula for a list of principal lower cones. -/
def listMatrix : List Term → Matrix 1
  | [] => .neg (.eqn .zero .zero)
  | e :: L => .either (scalarMatrix e) (listMatrix L)

theorem some_either (d : Term) (p q : Matrix n) :
    SomeAt d (.either p q) ↔ SomeAt d p ∨ SomeAt d q := by
  constructor
  · rintro ⟨X, hp | hq⟩
    · exact .inl ⟨X, hp⟩
    · exact .inr ⟨X, hq⟩
  · rintro (⟨X, hp⟩|⟨X, hq⟩)
    · exact ⟨X, .inl hp⟩
    · exact ⟨X, .inr hq⟩

theorem list_test (d : Term) (L : List Term) (live : ∀ e ∈ L, ¬ e ≃ₛ c) :
    SomeAt d (listMatrix L) ↔ ∃ e ∈ L, Fits d e := by
  induction L with
  | nil =>
    exact ⟨fun ⟨_, no⟩ => False.elim (no (.refl c)),
      fun ⟨_, h, _⟩ => False.elim (List.not_mem_nil h)⟩
  | cons e L ih =>
    rw [listMatrix, some_either, principal_test (live e (List.mem_cons_self ..)),
      ih (fun u hu => live u (List.mem_cons_of_mem _ hu))]
    constructor
    · rintro (yes|⟨u, hu, yes⟩)
      · exact ⟨e, List.mem_cons_self .., yes⟩
      · exact ⟨u, List.mem_cons_of_mem _ hu, yes⟩
    · rintro ⟨u, hu, yes⟩
      rcases List.mem_cons.mp hu with rfl|hu
      · exact .inl yes
      · exact .inr ⟨u, hu, yes⟩

/-- With finitely many cofinal source representatives there is a direct
    one-variable test for the converse. No missing-multiple premise is used. -/
theorem finite_cover_iff (hs : Live S) (L : List Term) (inside : ∀ e ∈ L, S e)
    (cofinal : ∀ d, S d → ∃ e ∈ L, Fits d e) (T : Term → Prop) :
    MustSome S T ↔ UpCover T S := by
  refine ⟨?_, must_some_of_cover hs⟩
  intro transfer
  have test := fun d => list_test d L (fun e he => hs e (inside e he))
  have yes := fun d sd => (test d).mpr (cofinal d sd)
  intro d td
  obtain ⟨e, he, de⟩ := (test d).mp (transfer 1 (listMatrix L) yes d td)
  exact ⟨e, inside e he, de⟩

/-- Closure only concerns nonneutral targets. -/
def Upper (S : Term → Prop) : Prop :=
  ∀ d, S d → ∀ e, ¬ e ≃ₛ c → Fits d e → S e

theorem upper_may_some (hs : Live S) (up : Upper T) :
    MaySome S T ↔ ∀ d, S d → T d := by
  rw [may_some_iff hs]
  exact ⟨fun cover d sd => by
    obtain ⟨e, te, ed⟩ := cover d sd
    exact up e te d (hs d sd) ed,
    fun subset d sd => ⟨d, subset d sd, fits_refl d⟩⟩

theorem upper_must_all (ht : Live T) (up : Upper S) :
    MustAll S T ↔ ∀ d, T d → S d := by
  rw [must_all_iff ht]
  exact ⟨fun cover d td => by
    obtain ⟨e, se, ed⟩ := cover d td
    exact up e se d (ht d td) ed,
    fun subset d td => ⟨d, subset d td, fits_refl d⟩⟩

theorem upper_cover (hs : Live S) (up : Upper S) (inh : ∃ d, S d) (ht : Live T) :
    UpCover T S := by
  obtain ⟨d, sd⟩ := inh
  intro e te
  exact ⟨act d e, up d sd _ (act_nonzero (hs d sd) (ht e te)) ⟨e, .refl _⟩,
    d, interchange _ _⟩

theorem upper_must_some (hs : Live S) (up : Upper S) (inh : ∃ d, S d) (p : Matrix n) :
    ForcedIn S (fun d => SomeAt d p) ↔ ∀ e : Term, ¬ e ≃ₛ c → SomeAt e p :=
  ⟨must_some_of_cover hs (upper_cover (T := fun e => ¬ e ≃ₛ c) hs up inh
      (fun _ he => he)) n p,
    fun all d sd => all d (hs d sd)⟩

theorem upper_may_all (hs : Live S) (up : Upper S) (inh : ∃ d, S d) (p : Matrix n) :
    PossibleIn S (fun d => AllAt d p) ↔ ∃ e : Term, ¬ e ≃ₛ c ∧ AllAt e p :=
  ⟨fun ⟨e, se, ok⟩ => ⟨e, hs e se, ok⟩,
    may_all_of_cover hs (upper_cover (T := fun e => ¬ e ≃ₛ c) hs up inh
      (fun _ he => he)) n p⟩

theorem upper_principal (up : Upper S) (he : ¬ e ≃ₛ c) :
    PossibleIn S (fun d => SomeAt d (scalarMatrix e)) ↔ S e :=
  ⟨fun ⟨d, sd, ok⟩ => up d sd e he ((principal_test he d).mp ok),
    fun se => ⟨e, se, (principal_test he e).mpr (fits_refl e)⟩⟩

theorem upper_exclusion (up : Upper S) (he : ¬ e ≃ₛ c) :
    ForcedIn S (fun d => AllAt d (.neg (scalarMatrix e))) ↔ ¬ S e :=
  ⟨fun all se => (all_not _ e).mp (all e se) ((principal_test he e).mpr (fits_refl e)),
    fun miss d sd => (all_not _ _).mpr (fun ok => miss ((upper_principal up he).mp
      ⟨d, sd, ok⟩))⟩

/-- The two existential claims may choose different assemblies. They have to hold
    at one coefficient. Adjacent targets force that coefficient to have a unit. -/
theorem adjacent_unit (d e : Term) (he : ¬ e ≃ₛ c) (hs : ¬ e ◇ a ≃ₛ c)
    (left : SomeAt d (scalarMatrix e)) (right : SomeAt d (scalarMatrix (e ◇ a))) :
    HasUnit d := by
  obtain ⟨x, hx⟩ := (principal_test he _).mp left
  obtain ⟨y, hy⟩ := (principal_test hs _).mp right
  have hit : act d (y ◇ mirror x) ≃ₛ a := by
    calc
      act d (y ◇ mirror x) ≃ₛ act d y ◇ act d (mirror x) := join_data _ _ _
      _ ≃ₛ (e ◇ a) ◇ mirror e := .pair hy ((must_reverse (lawful d) x).trans (mirror_congr hx))
      _ ≃ₛ a := (Eqv.pair (.swap _ _) (.refl _)).trans (undo_common a e)
  exact (nonzero_idempotent_iff_unit d).mp
    ((scalar_fits distinct_letters.2.2 d).mpr ⟨_, hit⟩)

theorem adjacent_conflict (up : Upper S) (hs : Live S)
    (left : S e) (right : S (e ◇ a)) (no : ¬ S a) :
    PossibleIn S (fun d => SomeAt d (scalarMatrix e)) ∧
    PossibleIn S (fun d => SomeAt d (scalarMatrix (e ◇ a))) ∧
    ¬ PossibleIn S (fun d => SomeAt d (scalarMatrix e) ∧ SomeAt d (scalarMatrix (e ◇ a))) := by
  refine ⟨(upper_principal up (hs e left)).mpr left,
    (upper_principal up (hs _ right)).mpr right, ?_⟩
  rintro ⟨d, sd, l, r⟩
  have unit := adjacent_unit d e (hs e left) (hs _ right) l r
  exact no (up d sd a distinct_letters.2.2 ((scalar_fits distinct_letters.2.2 d).mp
    ((nonzero_idempotent_iff_unit d).mpr unit)))

/- If one actual arithmetic realizes a comparison family, applying the same
    nonneutral instruction to all settings realizes every multiple of its
    coefficient. Reading on the image and extension from it work both ways. -/
variable {I : Type} {A : I → Term} {q : Reader}

theorem scaled_entry (hq : Respects q) (eq : act d t ≃ₛ e) (u x : Term) :
    deviceBit (pullReader t c q) d u x = deviceBit q e (act t u) x := by
  have hx : act t (act d x) ≃ₛ act e x :=
    (same_order (lawful t) (lawful d) x).trans
      ((nesting_action d t x).symm.trans (change_code eq x))
  have hu : embedAt t c u ≃ₛ act t u := neutral _
  rw [device_bit (pull_ok _ _ hq), transferred_bit hq (.inl (.refl t)) hu,
    device_bit hq, device_bit hq]
  exact bit_same hq (.refl _) (.inl hx)

theorem scale_panel (he : ¬ e ≃ₛ c) (eq : act d t ≃ₛ e) (A : I → Term) :
    PanelEq d A e (fun i => act t (A i)) := by
  intro F
  constructor
  · rintro ⟨f, hf, data⟩
    refine ⟨_, lift_ok t c f, fun i x => ?_⟩
    have h := scaled_entry (lift_ok t c f) eq (A i) x
    rw [recover_reader (fits_nonzero he eq) hf] at h
    exact (data i x).trans h
  · rintro ⟨f, hf, data⟩
    exact ⟨_, pull_ok t c hf, fun i x => (data i x).trans (scaled_entry hf eq _ _).symm⟩

/-- The family comes from d and A. A rival must supply distinct settings on
    the same tags and precisely the same records over all invariant tests. -/
def Admissible (d : Term) (A : I → Term) (e : Term) : Prop :=
  ¬ e ≃ₛ c ∧ ∃ B : I → Term, Separate B ∧ PanelEq d A e B

theorem admissible_inhabited (hd : ¬ d ≃ₛ c) (ha : Separate A) :
    ∃ e, Admissible d A e :=
  ⟨d, hd, A, ha, fun _ => Iff.rfl⟩

theorem admissible_upper (d : Term) (A : I → Term) : Upper (Admissible d A) := by
  rintro e ⟨_, B, hb, same⟩ h hh ⟨t, eq⟩
  refine ⟨hh, fun i => act t (B i), ?_, fun F => (same F).trans (scale_panel hh eq B F)⟩
  intro i j ok
  exact hb i j ((faithful t (fits_nonzero hh eq) _ _).mp ok)

theorem panel_must_some (hd : ¬ d ≃ₛ c) (ha : Separate A) (p : Matrix n) :
    ForcedIn (Admissible d A) (fun e => SomeAt e p) ↔
    ∀ e : Term, ¬ e ≃ₛ c → SomeAt e p :=
  upper_must_some (fun _ h => h.1) (admissible_upper d A) (admissible_inhabited hd ha) p

theorem panel_may_all (hd : ¬ d ≃ₛ c) (ha : Separate A) (p : Matrix n) :
    PossibleIn (Admissible d A) (fun e => AllAt e p) ↔
    ∃ e : Term, ¬ e ≃ₛ c ∧ AllAt e p :=
  upper_may_all (fun _ h => h.1) (admissible_upper d A) (admissible_inhabited hd ha) p

theorem panel_admission (d : Term) (A : I → Term) (he : ¬ e ≃ₛ c) :
    PossibleIn (Admissible d A) (fun u => SomeAt u (scalarMatrix e)) ↔ Admissible d A e :=
  upper_principal (admissible_upper d A) he

theorem panel_exclusion (d : Term) (A : I → Term) (he : ¬ e ≃ₛ c) :
    ForcedIn (Admissible d A) (fun u => AllAt u (.neg (scalarMatrix e))) ↔
      ¬ Admissible d A e :=
  upper_exclusion (admissible_upper d A) he

end Splitting.Logic
