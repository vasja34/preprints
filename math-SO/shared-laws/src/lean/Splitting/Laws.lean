import Splitting.Identities

namespace Splitting.Logic
open Splitting Splitting.Term Splitting.Marks Splitting.Panels Splitting.Identities

variable {n : Nat} {d e h t u : Term} {f : Term → Term}

/-- A block relation on the actual assemblies. -/
def Fits (d e : Term) : Prop := ∃ t, act d t ≃ₛ e

theorem fits_refl (d : Term) : Fits d d :=
  ⟨a, by rw [act_mark]; exact .refl _⟩

theorem fits_trans (de : Fits d e) (eh : Fits e h) : Fits d h := by
  obtain ⟨t, r⟩ := de
  obtain ⟨u, s⟩ := eh
  exact ⟨act t u, (nesting_action d t u).symm.trans ((change_code r u).trans s)⟩

theorem fits_congr (de : d ≃ₛ e) (tu : t ≃ₛ u) : Fits d t ↔ Fits e u :=
  ⟨fun ⟨x, ok⟩ => ⟨x, (change_code de.symm x).trans (ok.trans tu)⟩,
   fun ⟨x, ok⟩ => ⟨x, (change_code de x).trans (ok.trans tu.symm)⟩⟩

theorem fits_nonzero (he : ¬ e ≃ₛ c) (eq : act d t ≃ₛ e) : ¬ t ≃ₛ c :=
  fun bad => he (eq.symm.trans ((change_data _ bad).trans (act_neutral d)))

theorem scalar_fits (he : ¬ e ≃ₛ c) (d : Term) : ScalarWitness d e ↔ Fits d e := by
  rw [scalar_witness_iff]
  exact ⟨fun ⟨t, _, eq⟩ => ⟨t, eq⟩, fun ⟨t, eq⟩ => ⟨t, fits_nonzero he eq, eq⟩⟩

theorem fits_both (hd : ¬ d ≃ₛ c) (he : ¬ e ≃ₛ c) :
    Fits d e ∧ Fits e d ↔ SameTest d e := by
  rw [← scalar_fits he, ← scalar_fits hd]
  exact ⟨fun ⟨de, ed⟩ => mutual_scalars de ed,
    fun eq => ⟨((scalar_profiles_iff d e).mpr eq e).mpr (scalar_self e),
      ((scalar_profiles_iff d e).mpr eq d).mp (scalar_self d)⟩⟩

/-- Order of arguments follows source and target of the map. -/
def EmbedsBy (e d : Term) (f : Term → Term) : Prop :=
  AddMap f ∧ (∀ x y, f x ≃ₛ f y → x ≃ₛ y) ∧
  ∀ x y, f (law e x y) ≃ₛ law d (f x) (f y)

theorem embedding_code (k : EmbedsBy e d f) : act d (f a) ≃ₛ e := by
  have nonzero : ¬ f a ≃ₛ c :=
    fun bad => distinct_letters.2.2 (k.2.1 a c (bad.trans (must_fix k.1).symm))
  have atA := k.2.2 a a
  rw [observe_mark] at atA
  exact (scalar_cancel nonzero d e).mp (atA.symm.trans (from_mark k.1 e))

theorem embedding_unique (hd : ¬ d ≃ₛ c) {g : Term → Term}
    (k : EmbedsBy e d f) (l : EmbedsBy e d g) (x : Term) : f x ≃ₛ g x := by
  have eq := (faithful d hd _ _).mp ((embedding_code k).trans (embedding_code l).symm)
  exact (from_mark k.1 x).trans ((change_data x eq).trans (from_mark l.1 x).symm)

theorem substitution_embedding (he : ¬ e ≃ₛ c) (hit : act d t ≃ₛ e) :
    EmbedsBy e d (act t) := by
  refine ⟨lawful t, fun x y => (faithful t (fits_nonzero he hit) x y).mp, ?_⟩
  intro x y
  calc
    act t (law e x y) ≃ₛ act t (act (act d t) (act x y)) :=
      change_data t (change_code hit.symm _)
    _ ≃ₛ act t (act d (act t (act x y))) := change_data _ (nesting_action _ _ _)
    _ ≃ₛ act d (act t (act t (act x y))) := same_order (lawful t) (lawful d) _
    _ ≃ₛ act d (act t (act x (act t y))) :=
      change_data d (change_data t (same_order (lawful t) (lawful x) y))
    _ ≃ₛ law d (act t x) (act t y) := change_data d (nesting_action t x _).symm

theorem embedding_iff (he : ¬ e ≃ₛ c) (d : Term) :
    (∃ f, EmbedsBy e d f) ↔ Fits d e :=
  ⟨fun ⟨f, k⟩ => ⟨f a, embedding_code k⟩,
    fun ⟨_, hit⟩ => ⟨_, substitution_embedding he hit⟩⟩

/-- Quantifier-free matrices. The n variables may each occur any number of times. -/
inductive Matrix (n : Nat) where
  | eqn (p q : SheetExpr (Fin n))
  | neg (p : Matrix n)
  | both (p q : Matrix n)
  | either (p q : Matrix n)

def Holds (d : Term) (X : Fin n → Term) : Matrix n → Prop
  | .eqn p q => interpret d X p ≃ₛ interpret d X q
  | .neg p => ¬ Holds d X p
  | .both p q => Holds d X p ∧ Holds d X q
  | .either p q => Holds d X p ∨ Holds d X q

def SomeAt (d : Term) (p : Matrix n) : Prop := ∃ X, Holds d X p

def AllAt (d : Term) (p : Matrix n) : Prop := ∀ X, Holds d X p

/-- Explicit missing-multiple premise, restricted to two variables.
    This file does not assert that these matrices exist. -/
def Barrier : Prop :=
  ∀ h : Term, ¬ h ≃ₛ c → ∃ p : Matrix 2, ∀ d : Term, ¬ d ≃ₛ c →
    (SomeAt d p ↔ ¬ Fits h d)

theorem holds_congr {X Y : Fin n → Term} (eq : ∀ i, X i ≃ₛ Y i)
    (d : Term) (p : Matrix n) : Holds d X p ↔ Holds d Y p := by
  induction p with
  | eqn p q =>
    have hp := interpret_congr d eq p
    have hq := interpret_congr d eq q
    exact ⟨fun h => hp.symm.trans (h.trans hq), fun h => hp.trans (h.trans hq.symm)⟩
  | neg _ ih => exact not_congr ih
  | both _ _ ih jh => exact and_congr ih jh
  | either _ _ ih jh => exact or_congr ih jh

theorem interpret_embedding (k : EmbedsBy e d f) (X : Fin n → Term)
    (p : SheetExpr (Fin n)) :
    f (interpret e X p) ≃ₛ interpret d (fun i => f (X i)) p := by
  induction p with
  | var _ => exact .refl _
  | zero => exact must_fix k.1
  | pair _ _ ih jh => exact (k.1.2 _ _).trans (.pair ih jh)
  | bar _ ih => exact (must_reverse k.1 _).trans (mirror_congr ih)
  | prod _ _ ih jh =>
    exact (k.2.2 _ _).trans
      (change_data d ((change_code ih _).trans (change_data _ jh)))

theorem holds_embedding (k : EmbedsBy e d f) (X : Fin n → Term) (p : Matrix n) :
    Holds e X p ↔ Holds d (fun i => f (X i)) p := by
  induction p with
  | eqn p q =>
    have hp := interpret_embedding k X p
    have hq := interpret_embedding k X q
    exact ⟨fun h => hp.symm.trans ((k.1.1 _ _ h).trans hq),
      fun h => k.2.1 _ _ (hp.trans (h.trans hq.symm))⟩
  | neg _ ih => exact not_congr ih
  | both _ _ ih jh => exact and_congr ih jh
  | either _ _ ih jh => exact or_congr ih jh

theorem some_down (he : ¬ e ≃ₛ c) (de : Fits d e) (p : Matrix n) :
    SomeAt e p → SomeAt d p := by
  obtain ⟨f, k⟩ := (embedding_iff he _).mpr de
  exact fun ⟨X, h⟩ => ⟨_, (holds_embedding k X p).mp h⟩

theorem all_up (he : ¬ e ≃ₛ c) (de : Fits d e) (p : Matrix n) :
    AllAt d p → AllAt e p := by
  obtain ⟨f, k⟩ := (embedding_iff he _).mpr de
  exact fun all X => (holds_embedding k X p).mpr (all _)

theorem reference_tuple (hd : ¬ d ≃ₛ c) (X : Fin n → Term) (p : Matrix n) :
    Holds d X p ↔ Holds a (fun i => act d (X i)) p :=
  holds_embedding (substitution_embedding (d := a) (t := d) hd (.refl d)) X p

theorem reference_spectrum (hd : ¬ d ≃ₛ c) (p : Matrix n) :
    SomeAt d p ↔ ∃ Y : Fin n → Term, Holds a Y p ∧ ∀ i, Fits d (Y i) := by
  constructor
  · rintro ⟨X, ok⟩
    exact ⟨_, (reference_tuple hd X p).mp ok, fun i => ⟨X i, .refl _⟩⟩
  · rintro ⟨Y, ok, hits⟩
    obtain ⟨X, hX⟩ := Classical.axiomOfChoice hits
    exact ⟨X, (reference_tuple hd X p).mpr ((holds_congr hX _ _).mpr ok)⟩

def scalarMatrix (h : Term) : Matrix 1 :=
  .both (.neg (.eqn (.var 0) .zero))
    (.eqn (.prod (.var 0) (.var 0)) (actionExpr (.var 0) h))

theorem scalar_matrix (h d : Term) : SomeAt d (scalarMatrix h) ↔ ScalarWitness d h := by
  constructor
  · rintro ⟨X, hx, ok⟩
    change interpret d X (.prod (.var 0) (.var 0)) ≃ₛ
      interpret d X (actionExpr (.var 0) h) at ok
    rw [interpret_action] at ok
    exact ⟨X 0, hx, ok⟩
  · rintro ⟨x, hx, ok⟩
    refine ⟨fun _ => x, hx, ?_⟩
    change interpret d (fun _ => x : Fin 1 → Term) (.prod (.var 0) (.var 0)) ≃ₛ
      interpret d (fun _ => x) (actionExpr (.var 0) h)
    rw [interpret_action]
    exact ok

theorem principal_test (he : ¬ e ≃ₛ c) (d : Term) :
    SomeAt d (scalarMatrix e) ↔ Fits d e :=
  (scalar_matrix e d).trans (scalar_fits he d)

theorem point_order (he : ¬ e ≃ₛ c) (d : Term) :
    (∀ n, ∀ p : Matrix n, SomeAt e p → SomeAt d p) ↔ Fits d e :=
  ⟨fun transfer => (principal_test he d).mp (transfer 1 (scalarMatrix e)
      ((principal_test he e).mpr (fits_refl e))),
   fun de _ p => some_down he de p⟩

theorem point_agreement (hd : ¬ d ≃ₛ c) (he : ¬ e ≃ₛ c) :
    (∀ n, ∀ p : Matrix n, SomeAt d p ↔ SomeAt e p) ↔ SameTest d e := by
  rw [← fits_both hd he]
  exact ⟨fun eq => ⟨(point_order he _).mp (fun n p => (eq n p).mpr),
                      (point_order hd _).mp (fun n p => (eq n p).mp)⟩,
    fun ⟨de, ed⟩ n p => ⟨some_down hd ed p, some_down he de p⟩⟩

end Splitting.Logic
