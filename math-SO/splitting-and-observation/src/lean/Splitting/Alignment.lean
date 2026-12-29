import Splitting.Pairs

/-! Reading a choice without seeing or independently calibrating the detector. -/
namespace Splitting
open Term
universe u
variable {R : Type u} {q : Term → R}

def row (q : Term → R) (d v x : Term) := q (law d x a ◇ v)

theorem row_a (q : Term → R) (v x : Term) : row q a v x = q (x ◇ v) := by
  rw [row,law,act_mark,act]

theorem row_b (q : Term → R) (v x : Term) : row q b v x = q (mirror x ◇ v) := by
  rw [row,law,act_mark,act]

theorem slide (u v x : Term) : x ◇ (v ◇ mirror u) ◇ u ≃ₛ x ◇ v :=
  (Eqv.assoc _ _ _).trans (.pair (.refl _) ((Eqv.swap _ _).trans (difference v u)))

theorem shift_a (hq : Respects q) (u v x : Term) :
    row q a v x = row q a u (x ◇ (v ◇ mirror u)) := by
  rw [row_a,row_a]
  exact hq _ _ (slide _ _ _).symm

theorem shift_b (hq : Respects q) (u v x : Term) :
    row q b v x = row q b u (x ◇ mirror (v ◇ mirror u)) := by
  rw [row_b,row_b,mirror,reverse_twice]
  exact hq _ _ (slide _ _ _).symm

def Tie (r : Term → Term → R) (u v : Term) : Prop :=
  ∀ x, r u (x ◇ (v ◇ mirror u)) = r u (x ◇ mirror (v ◇ mirror u))

theorem compare_shifts (hq : Respects q) (u d : Term) :
    (∀ x, q (x ◇ d ◇ u) = q (x ◇ mirror d ◇ u)) ↔ record q d = record q (mirror d) := by
  have k (t x : Term) : q (x ◇ t ◇ u) = record q t (x ◇ u) :=
    hq _ _ ((Eqv.pair (.swap _ _) (.refl _)).trans (.assoc _ _ _))
  simp only [k]
  constructor
  · intro h
    funext z
    have e := h (z ◇ mirror u)
    rw [record,record,hq _ _ (.pair (.refl d) (place z u)),
        hq _ _ (.pair (.refl (mirror d)) (place z u))] at e
    exact e
  · intro h x; rw [h]

theorem tie_iff (hq : Respects q) {w : Term} (hw : w = a ∨ w = b) (u v : Term) :
    Tie (row q w) u v ↔ record q (v ◇ mirror u) = record q (mirror (v ◇ mirror u)) := by
  rw [← compare_shifts hq u]
  rcases hw with rfl|rfl
  · simp only [Tie,row_a]
  · unfold Tie
    constructor
    · intro h x
      have e := (h (mirror x)).symm
      rw [row_b,row_b,mirror,reverse_twice,reverse_twice,mirror,reverse_twice] at e
      exact e
    · intro h x
      rw [row_b,row_b,mirror.eq_4 x _,mirror.eq_4 x _,reverse_twice]
      exact (h (mirror x)).symm

theorem alignment (hq : Respects q) {w : Term} (hw : w = a ∨ w = b)
    {s : Term → Prop} {u : Term} (gen : Span s u a) :
    (∀ v, s v → Tie (row q w) u v) ↔ Blind q := by
  constructor
  · intro h
    apply (blind_iff hq).mpr
    suffices f : ∀ d, Span s u d → record q d = record q (mirror d) from f a gen
    intro d hd
    induction hd with
    | base => rfl
    | diff v hv => exact (tie_iff hq hw _ _).mp (h v hv)
    | transport _ e ih =>
      exact (record_respects hq _ _ e).symm.trans (ih.trans (record_respects hq _ _ (mirror_congr e)))
    | combine _ _ i j => exact record_pair hq i j
    | reverse _ i => exact record_mirror hq i
  · intro h v _
    apply (tie_iff hq hw _ _).mpr
    funext z
    have e := h (v ◇ mirror u) a z
    unfold law at e
    rw [act_mark] at e
    exact e

theorem cross_detector (hq : Respects q) {r : Term → R} (hr : Respects r)
    {s : Term → Prop} {u : Term} (hu : s u) (gen : Span s u a)
    (same : ∀ v, s v → ∀ x, row q a v x = row r b v x) : Blind q ∧ Blind r := by
  have eq (v : Term) (hv : s v) (x : Term) :
      row q a u (x ◇ (v ◇ mirror u)) = row r b u (x ◇ mirror (v ◇ mirror u)) :=
    (shift_a hq u v x).symm.trans ((same v hv x).trans (shift_b hr u v x))
  exact ⟨(alignment hq (.inl rfl) gen).mp
      (fun v hv x => (eq v hv x).trans (same u hu _).symm),
    (alignment hr (.inr rfl) gen).mp
      (fun v hv x => (same u hu _).symm.trans (eq v hv x))⟩

theorem same_detector (hq : Respects q) {r : Term → R} (hr : Respects r)
    {s : Term → Prop} {u : Term} (hu : s u) (gen : Span s u a)
    (same : ∀ v, s v → ∀ x, row q a v x = row r b v x) : q = r := by
  have hrb := (cross_detector hq hr hu gen same).2
  funext z
  have k := same u hu (z ◇ mirror u)
  rw [row_a,row_b, hq _ _ (place _ _)] at k
  exact k.trans (((reflection r u).mp (fun x y => hrb x y u) _).symm.trans (hr _ _ (place _ _)))

end Splitting
