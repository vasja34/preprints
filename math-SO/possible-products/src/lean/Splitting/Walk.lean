import Splitting.Erase

namespace Splitting.Marks
open Splitting Splitting.Term

abbrev Kept := Entry → Prop
abbrev Answers := Entry → Bool

def firstEnd (e : Entry) : Term := e.2 ◇ e.1
def lastEnd (e : Entry) : Term := mirror e.2 ◇ e.1

/-- The index list contains the retained entries actually crossed, in order.
    Zero-cost structural replacements may occur between any two steps. -/
inductive Walk (K : Kept) : Term → Term → List Entry → Prop where
  | free {p r : Term} : p ≃ₛ r → Walk K p r []
  | cross {e : Entry} : K e → Walk K (firstEnd e) (lastEnd e) [e]
  | back {p r : Term} {L : List Entry} : Walk K p r L → Walk K r p L.reverse
  | join {p r t : Term} {L M : List Entry} :
      Walk K p r L → Walk K r t M → Walk K p t (L ++ M)

def Linked (K : Kept) (p r : Term) : Prop := ∃ L, Walk K p r L

def switches (F : Answers) : List Entry → Bool
  | [] => false
  | e :: L => xor (F e) (switches F L)

def Fits (K : Kept) (F : Answers) (q : Reader) : Prop :=
  Respects q ∧ ∀ e, K e → bit q e.1 e.2 = F e

def Realized (K : Kept) (F : Answers) : Prop := ∃ q, Fits K F q

def Forced (K : Kept) (F : Answers) (p r : Term) : Prop :=
  ∀ q s, Fits K F q → Fits K F s → xor (q p) (q r) = xor (s p) (s r)

def ClosedDark (K : Kept) (F : Answers) : Prop :=
  ∀ p L, Walk K p p L → switches F L = false

variable {K : Kept} {F : Answers} {p r t : Term} {e : Entry}
variable {L M : List Entry} {q s : Reader}

theorem switches_join (F : Answers) (L M : List Entry) :
    switches F (L ++ M) = xor (switches F L) (switches F M) := by
  induction L with
  | nil => simp [switches]
  | cons x xs ih => simp only [List.cons_append, switches, ih, Bool.xor_assoc]

theorem switches_back (F : Answers) (L : List Entry) :
    switches F L.reverse = switches F L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, switches_join, ih, switches, switches, switches,
      Bool.xor_false, Bool.xor_comm]

theorem read_walk (h : Fits K F q) (w : Walk K p r L) :
    switches F L = xor (q p) (q r) := by
  induction w with
  | free e => rw [switches, h.1 _ _ e, Bool.xor_self]
  | cross ok =>
    rw [switches, switches, Bool.xor_false, ← h.2 _ ok]
    rfl
  | back _ ih => rw [switches_back, ih, Bool.xor_comm]
  | join _ _ ih jh =>
    rw [switches_join, ih, jh, Bool.xor_comm (xor _ _) (xor _ _), ← xor_step]

theorem linked_forces (h : Linked K p r) : Forced K F p r := by
  obtain ⟨L, w⟩ := h
  exact fun _ _ fit fit' => (read_walk fit w).symm.trans (read_walk fit' w)

theorem linked_self (K : Kept) (p : Term) : Linked K p p :=
  ⟨[], .free (.refl p)⟩

theorem linked_join (h : Linked K p r) (k : Linked K r t) : Linked K p t := by
  obtain ⟨_, a₁⟩ := h
  obtain ⟨_, a₂⟩ := k
  exact ⟨_, .join a₁ a₂⟩

theorem linked_reverse (h : Linked K p r) : Linked K r p := by
  obtain ⟨_, w⟩ := h
  exact ⟨_, .back w⟩

theorem linked_along (p : Term) (w : Walk K r t L) : Linked K p r ↔ Linked K p t :=
  ⟨fun k => linked_join k ⟨_, w⟩, fun k => linked_join k ⟨_, .back w⟩⟩

/-- Mark exactly the reachable objects. -/
noncomputable def side (K : Kept) (p t : Term) : Bool :=
  @decide (Linked K p t) (Classical.propDecidable _)

theorem side_at (K : Kept) (p t : Term) : side K p t = true ↔ Linked K p t := by
  classical
  exact decide_eq_true_iff

theorem side_along (p : Term) (w : Walk K r t L) : side K p r = side K p t :=
  Bool.eq_iff_iff.mpr ((side_at _ _ _).trans ((linked_along p w).trans (side_at _ _ _).symm))

theorem side_invariant (K : Kept) (p : Term) : Respects (side K p) :=
  fun _ _ h => side_along p (.free h)

theorem flip_preserves (fit : Fits K F q) (p : Term) : Fits K F (delta q (side K p)) := by
  refine ⟨delta_respects fit.1 (side_invariant K p), fun j hj => ?_⟩
  have eq : side K p (j.2 ◇ j.1) = side K p (mirror j.2 ◇ j.1) :=
    side_along p (.cross hj)
  rw [← fit.2 j hj, bit, bit, delta, delta, eq]
  cases q (j.2 ◇ j.1) <;> cases q (mirror j.2 ◇ j.1) <;>
    cases side K p (mirror j.2 ◇ j.1) <;> rfl

theorem flip_changes (q : Reader) (no : ¬ Linked K p r) :
    xor (delta q (side K p) p) (delta q (side K p) r) = !(xor (q p) (q r)) := by
  have lit := (side_at K p p).mpr (linked_self _ _)
  have dark : side K p r = false :=
    (Bool.not_eq_true _).mp (fun h => no ((side_at _ _ _).mp h))
  rw [delta, delta, lit, dark]
  cases q p <;> cases q r <;> rfl

theorem other_world (fit : Fits K F q) (no : ¬ Linked K p r) :
    ∃ s, Fits K F s ∧ xor (s p) (s r) = !(xor (q p) (q r)) :=
  ⟨delta q (side K p), flip_preserves fit p, flip_changes q no⟩

theorem forced_iff (ok : Realized K F) (p r : Term) :
    Forced K F p r ↔ Linked K p r := by
  refine ⟨fun forced => ?_, linked_forces⟩
  obtain ⟨q, fit⟩ := ok
  apply Classical.byContradiction
  intro no
  obtain ⟨s, same, changed⟩ := other_world fit no
  have bad := (forced q s fit same).trans changed
  cases h : xor (q p) (q r) <;> rw [h] at bad <;> cases bad

theorem target_walk (ok : Realized K F) (u x : Term) :
    (∀ q s, Fits K F q → Fits K F s → bit q u x = bit s u x) ↔
      ∃ L, Walk K (x ◇ u) (mirror x ◇ u) L :=
  forced_iff ok _ _

def GlobalRecovery (K : Kept) : Prop :=
  ∀ q s : Reader, Respects q → Respects s →
    (∀ e, K e → bit q e.1 e.2 = bit s e.1 e.2) → ∀ u, Intact q s u

theorem global_iff_walk (K : Kept) :
    GlobalRecovery K ↔ ∀ u x, Linked K (x ◇ u) (mirror x ◇ u) := by
  constructor
  · intro every u x
    have ok : Realized K (fun _ => false) := ⟨blank, one_answer.1, fun _ _ => rfl⟩
    apply (forced_iff ok _ _).mp
    intro q s hq hs
    exact every q s hq.1 hs.1 (fun j hj => (hq.2 j hj).trans (hs.2 j hj).symm) u x
  · intro walks q s hq hs agree u x
    let F : Answers := fun j => bit s j.1 j.2
    exact linked_forces (F := F) (walks u x) q s ⟨hq, agree⟩ ⟨hs, fun _ _ => rfl⟩

theorem schedule_walk (S : Schedule) (m : Mask) :
    Restores S m ↔ ∀ u x, Linked (Available S m) (x ◇ u) (mirror x ◇ u) := by
  rw [← global_iff_walk]
  constructor
  · intro restore q s hq hs data
    apply restore q s hq hs
    intro u hu
    apply (omit_trivial hq hs u _).mpr
    intro x visible ne
    exact data (u, x) ⟨hu, visible, ne⟩
  · intro global q s hq hs data
    exact global q s hq hs (fun j hj => data j.1 hj.1 j.2 hj.2.1)

/- Consistency of prescribed answers. -/
theorem realized_closed (ok : Realized K F) : ClosedDark K F := by
  obtain ⟨q, fit⟩ := ok
  intro p L w
  rw [read_walk fit w, Bool.xor_self]

theorem same_switches (ok : ClosedDark K F) (w : Walk K p r L) (w' : Walk K p r M) :
    switches F L = switches F M := by
  have h := ok _ _ (.join w (.back w'))
  rw [switches_join, switches_back] at h
  revert h
  cases switches F L <;> cases switches F M <;> decide

noncomputable def origin (K : Kept) (p : Term) : Term :=
  @Classical.epsilon Term ⟨c⟩ (Linked K p)

theorem reaches_origin (K : Kept) (p : Term) : Linked K p (origin K p) :=
  @Classical.epsilon_spec Term (Linked K p) ⟨p, linked_self K p⟩

theorem origin_same (w : Walk K p r L) : origin K p = origin K r := by
  have eq : Linked K p = Linked K r := by
    funext z
    exact propext ⟨fun h => linked_join ⟨_, .back w⟩ h, fun h => linked_join ⟨_, w⟩ h⟩
  unfold origin
  rw [eq]

noncomputable def route (K : Kept) (p : Term) : List Entry :=
  Classical.choose (reaches_origin K p)

theorem route_walk (K : Kept) (p : Term) : Walk K p (origin K p) (route K p) :=
  Classical.choose_spec (reaches_origin K p)

/-- Give the origin of each connected class the mark false and propagate. -/
noncomputable def propagated (K : Kept) (F : Answers) : Reader :=
  fun p => switches F (route K p)

theorem propagated_walk (ok : ClosedDark K F) (w : Walk K p r L) :
    xor (propagated K F p) (propagated K F r) = switches F L := by
  have tail := route_walk K r
  rw [← origin_same w] at tail
  have eq := same_switches ok (.join (route_walk K p) (.back tail)) w
  rw [switches_join, switches_back] at eq
  exact eq

theorem propagated_fits (ok : ClosedDark K F) : Fits K F (propagated K F) := by
  constructor
  · intro x y h
    have eq := propagated_walk ok (.free h)
    rw [switches] at eq
    revert eq
    cases propagated K F x <;> cases propagated K F y <;> decide
  · intro j hj
    have eq := propagated_walk ok (.cross hj)
    rw [switches, switches, Bool.xor_false] at eq
    exact eq

theorem realization_iff (K : Kept) (F : Answers) : Realized K F ↔ ClosedDark K F :=
  ⟨realized_closed, fun ok => ⟨propagated K F, propagated_fits ok⟩⟩

/- Section 6. Three available marks. Only BB changes. -/
inductive Mark3 where
  | black | white | third
  deriving DecidableEq

def tint (change : Bool) (t : Term) : Mark3 :=
  if normal t = normal (a ◇ a) ∨ normal t = normal ((a ◇ a) ◇ (a ◇ a))
  then .white
  else if change = true ∧ normal t = normal (b ◇ b) then .third else .black

def contrast (f : Term → Mark3) (u x : Term) : Bool :=
  decide (f (x ◇ u) ≠ f (mirror x ◇ u))

theorem tint_respects (change : Bool) : Respects (tint change) := by
  intro x y h
  unfold tint
  rw [(normal_iff _ _).mp h]

theorem tint_changes_only (t : Term) (h : ¬ t ≃ₛ b ◇ b) :
    tint false t = tint true t := by
  have hn : normal t ≠ normal (b ◇ b) := fun e => h ((normal_iff _ _).mpr e)
  simp [tint, hn]

theorem tint_BB (change : Bool) (h : t ≃ₛ b ◇ b) :
    tint change t = if change then .third else .black := by
  rw [tint_respects change _ _ h]
  cases change <;> decide

theorem tint_partner {u x : Term} (hu : u = c ∨ u = a) (h : x ◇ u ≃ₛ b ◇ b)
    (change : Bool) : tint change (mirror x ◇ u) = .white := by
  have e : x ≃ₛ (b ◇ b) ◇ mirror u := cancel (h.trans (place _ _).symm)
  rw [tint_respects change _ _ (.pair (mirror_congr e) (.refl u))]
  rcases hu with rfl|rfl <;> cases change <;> decide

theorem incident_contrast {u x : Term} (hu : u = c ∨ u = a) (h : x ◇ u ≃ₛ b ◇ b)
    (change : Bool) : contrast (tint change) u x = true := by
  rw [contrast, tint_BB change h, tint_partner hu h change]
  cases change <;> decide

theorem contrast_reverse (g : Term → Mark3) (u x : Term) :
    contrast g u (mirror x) = contrast g u x := by
  rw [contrast, contrast, reverse_twice]
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans
    ((not_congr eq_comm).trans decide_eq_true_iff.symm))

theorem contrast_same {u : Term} (hu : u = c ∨ u = a) (x : Term) :
    contrast (tint false) u x = contrast (tint true) u x := by
  by_cases h : normal (x ◇ u) = normal (b ◇ b)
  · have e := (normal_iff _ _).mpr h
    rw [incident_contrast hu e false, incident_contrast hu e true]
  by_cases k : normal (mirror x ◇ u) = normal (b ◇ b)
  · have e := (normal_iff _ _).mpr k
    rw [← contrast_reverse _ u x, ← contrast_reverse (tint true) u x,
      incident_contrast hu e false, incident_contrast hu e true]
  have hp : ¬ x ◇ u ≃ₛ b ◇ b := fun e => h ((normal_iff _ _).mp e)
  have hr : ¬ mirror x ◇ u ≃ₛ b ◇ b := fun e => k ((normal_iff _ _).mp e)
  rw [contrast, contrast, tint_changes_only _ hp, tint_changes_only _ hr]

theorem three_marks :
    (∀ f, Respects (tint f)) ∧
    (∀ x, contrast (tint false) c x = contrast (tint true) c x) ∧
    (∀ x, contrast (tint false) a x = contrast (tint true) a x) ∧
    contrast (tint false) b a = false ∧ contrast (tint true) b a = true ∧
    tint true c = .black ∧ tint true (a ◇ a) = .white ∧ tint true (b ◇ b) = .third :=
  ⟨tint_respects, contrast_same (.inl rfl), contrast_same (.inr rfl),
    by decide, by decide, by decide, by decide, by decide⟩

/-- Same physical target and actual two-step walk for the three-mark example. -/
theorem three_mark_walk :
    Walk (fun e => e.1 = c ∨ e.1 = a) (a ◇ b) (mirror a ◇ b) [(a, a), (c, a ◇ a)] := by
  let K : Kept := fun e => e.1 = c ∨ e.1 = a
  have head : Walk K (a ◇ b) (a ◇ a) [(a, a)] :=
    .join (.free (.swap a b)) (.back (.cross (e := (a, a)) (.inr rfl)))
  have mid : Walk K (a ◇ a) ((a ◇ a) ◇ c) [] := .free (neutral _).symm
  have tail : Walk K ((a ◇ a) ◇ c) ((b ◇ b) ◇ c) [(c, a ◇ a)] :=
    .cross (e := (c, a ◇ a)) (.inl rfl)
  have last : Walk K ((b ◇ b) ◇ c) (b ◇ b) [] := .free (neutral _)
  exact .join head (.join mid (.join tail last))

end Splitting.Marks
