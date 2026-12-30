import Splitting.Pairs
import Splitting.Arbitrary

namespace Splitting.Marks
open Splitting Splitting.Term

abbrev Reader := Term → Bool

def bit (q : Reader) (u x : Term) : Bool :=
  xor (q (x ◇ u)) (q (mirror x ◇ u))

def delta (q r : Reader) : Reader := fun z => xor (q z) (r z)

def SameTest (x y : Term) : Prop := x ≃ₛ y ∨ x ≃ₛ mirror y

def Intact (q r : Reader) (u : Term) : Prop := ∀ x, bit q u x = bit r u x

def Recovers (s : Term → Prop) : Prop :=
  ∀ q r : Reader, Respects q → Respects r →
    (∀ u, s u → Intact q r u) → ∀ u, Intact q r u

variable {q r : Reader} {u v w x y : Term}

theorem product_bit (q : Reader) (u x y : Term) :
    xor (q (law a x y ◇ u)) (q (law b x y ◇ u)) = bit q u (act x y) := rfl

theorem input_bit (q : Reader) (u x : Term) :
    xor (q (law a x a ◇ u)) (q (law b x a ◇ u)) = bit q u x := by
  rw [product_bit, act_mark]

theorem bit_congr (hq : Respects q) (hu : u ≃ₛ v) (hx : x ≃ₛ y) :
    bit q u x = bit q v y := by
  unfold bit
  rw [hq _ _ (.pair hx hu), hq _ _ (.pair (mirror_congr hx) hu)]

theorem bit_exchange (q : Reader) (u x : Term) : bit q u (mirror x) = bit q u x := by
  unfold bit
  rw [reverse_twice]
  cases q (x ◇ u) <;> cases q (mirror x ◇ u) <;> rfl

theorem bit_same (hq : Respects q) (hu : u ≃ₛ v) (h : SameTest x y) :
    bit q u x = bit q v y := by
  rcases h with e|e
  · exact bit_congr hq hu e
  · exact (bit_congr hq hu e).trans (bit_exchange q v y)

/-- The same unordered pair of endpoint classes has a unique setting class
    and a unique input up to reflection. -/
def SameEntry (u x v y : Term) : Prop :=
  (x ◇ u ≃ₛ y ◇ v ∧ mirror x ◇ u ≃ₛ mirror y ◇ v) ∨
    (x ◇ u ≃ₛ mirror y ◇ v ∧ mirror x ◇ u ≃ₛ y ◇ v)

theorem entry_iff (u x v y : Term) : SameEntry u x v y ↔ u ≃ₛ v ∧ SameTest x y := by
  have mid (t z : Term) : (z ◇ t) ◇ (mirror z ◇ t) ≃ₛ t ◇ t :=
    (shuffle z t (mirror z) t).trans
      ((Eqv.pair (opposite z) (.refl _)).trans (first_neutral _))
  constructor
  · intro h
    have hu : u ≃ₛ v := by
      apply (double_cancel _ _).mp
      apply (mid u x).symm.trans
      rcases h with ⟨h, k⟩|⟨h, k⟩
      · exact (Eqv.pair h k).trans (mid v y)
      · exact (Eqv.pair h k).trans ((Eqv.swap _ _).trans (mid v y))
    refine ⟨hu, ?_⟩
    rcases h with ⟨h, _⟩|⟨h, _⟩
    · exact .inl (cancel (h.trans (.pair (.refl _) hu.symm)))
    · exact .inr (cancel (h.trans (.pair (.refl _) hu.symm)))
  · rintro ⟨hu, hx|hx⟩
    · exact .inl ⟨.pair hx hu, .pair (mirror_congr hx) hu⟩
    · have h := mirror_congr hx
      rw [reverse_twice] at h
      exact .inr ⟨.pair hx hu, .pair h hu⟩

theorem bit_trivial (hq : Respects q) (hx : x ≃ₛ c) : bit q u x = false := by
  unfold bit
  rw [hq _ _ (.pair ((fixed x).mpr hx) (.refl u))]
  cases q (mirror x ◇ u) <;> rfl

theorem cross_eq (i j k l : Bool) : xor i j = xor k l ↔ xor i k = xor j l := by
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem delta_respects (hq : Respects q) (hr : Respects r) : Respects (delta q r) := by
  intro t z h
  unfold delta
  rw [hq _ _ h, hr _ _ h]

theorem equal_bit (q r : Reader) (u x : Term) :
    bit q u x = bit r u x ↔ delta q r (x ◇ u) = delta q r (mirror x ◇ u) :=
  cross_eq _ _ _ _

theorem intact_iff (q r : Reader) (u : Term) : Intact q r u ↔ Like (delta q r) u := by
  rw [reflection]
  exact forall_congr' (equal_bit q r u)

theorem everywhere_iff (q r : Reader) : (∀ u, Intact q r u) ↔ Blind (delta q r) := by
  exact ⟨fun h x y z => (intact_iff q r z).mp (h z) x y,
    fun h u => (intact_iff q r u).mpr (fun x y => h x y u)⟩

theorem recovers_iff (s : Term → Prop) : Recovers s ↔ Tells s := by
  constructor
  · intro ha t ht hs
    have id : delta t blank = t := by
      funext z
      unfold delta blank
      cases t z <;> rfl
    rw [← id, ← everywhere_iff]
    apply ha t blank ht one_answer.1
    intro u hu
    rw [intact_iff, id]
    exact hs u hu
  · intro hs t z ht hz rows
    exact (everywhere_iff _ _).mpr
      (hs _ (delta_respects ht hz) (fun u hu => (intact_iff _ _ _).mp (rows u hu)))

theorem complete_criterion {s : Term → Prop} (hu : s u) :
    Recovers s ↔ Span s u a :=
  (recovers_iff s).trans (settings_iff hu)

/-- Every term in a deletion list rules out both orientations, including all
    equivalent spellings. Neutral input is harmless even if listed. -/
def Visible (L : List Term) (x : Term) : Prop := ∀ y, y ∈ L → ¬ SameTest x y

def Survives (q r : Reader) (u : Term) (L : List Term) : Prop :=
  ∀ x, Visible L x → bit q u x = bit r u x

theorem omit_trivial (hq : Respects q) (hr : Respects r) (u : Term) (L : List Term) :
    Survives q r u L ↔ ∀ x, Visible L x → ¬ x ≃ₛ c → bit q u x = bit r u x := by
  refine ⟨fun h x hv _ => h x hv, ?_⟩
  intro h x hv
  by_cases e : normal x = normal c
  · have hx := (normal_iff _ _).mpr e
    exact (bit_trivial hq hx).trans (bit_trivial hr hx).symm
  · exact h x hv (fun k => e ((normal_iff _ _).mp k))

def jump (v w : Term) : Term := (w ◇ mirror v) ◇ (w ◇ mirror v)

theorem jump_nontrivial (vw : ¬ v ≃ₛ w) : ¬ jump v w ≃ₛ c := by
  intro h
  have e := (double_cancel (w ◇ mirror v) c).mp (h.trans cc.symm)
  exact vw ((neutral v).symm.trans ((Eqv.pair (.refl _) e.symm).trans (difference w v)))

theorem jump_period {R : Type} {q : Term → R} (hq : Respects q) (hv : Like q v) (hw : Like q w) :
    record q (jump v w) = record q c := by
  let d := w ◇ mirror v
  have h : record q d = record q (mirror d) :=
    (good_shift hq hv _).mp ((like_equiv hq (difference w v)).mpr hw)
  exact (record_stable hq _ _ d h).trans
    (record_respects hq _ _ ((Eqv.swap _ _).trans (opposite d)))

/-- An unbounded supply of written runs. -/
def visit : Nat → Run
  | 0 => .tip
  | n + 1 => .more (visit n)

theorem visit_injective {i j : Nat} (h : visit i = visit j) : i = j := by
  induction i generalizing j with
  | zero => cases j <;> first | rfl | cases h
  | succ i ih =>
    cases j with
    | zero => cases h
    | succ j => exact congrArg Nat.succ (ih (Run.more.inj h))

def shifted (x p : Term) (n : Nat) : Term :=
  act p (showForm (.pos (visit n))) ◇ x

theorem shifted_injective {p : Term} (hp : ¬ p ≃ₛ c) {i j : Nat}
    (h : shifted x p i ≃ₛ shifted x p j) : i = j := by
  have e := (normal_iff _ _).mp ((faithful p hp _ _).mp (cancel h))
  rw [normal_show, normal_show] at e
  exact visit_injective (Form.pos.inj e)

theorem shifted_record {R : Type} {q : Term → R} {p : Term} (hq : Respects q) (hp : record q p = record q c)
    (x : Term) (n : Nat) : record q (shifted x p n) = record q x := by
  let t := showForm (.pos (visit n))
  have e : record q (act p t) = record q c :=
    (record_map hq hp (code_add t)).trans (record_respects hq _ _ (.refl c))
  exact (record_stable hq _ _ x e).trans (record_respects hq _ _ (first_neutral x))

theorem distinct_visits {p : Term} (hp : ¬ p ≃ₛ c) (x : Term)
    {ns : List Nat} (hn : ns.Nodup) :
    (ns.map (fun n => normal (shifted x p n))).Nodup := by
  induction ns with
  | nil => exact .nil
  | cons i is ih =>
    obtain ⟨hi, his⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih his⟩
    intro h
    obtain ⟨j, hj, e⟩ := List.mem_map.mp h
    exact hi ((shifted_injective hp ((normal_iff _ _).mpr e)) ▸ hj)

/-- A finite counting argument specialised to written forms. -/
theorem take_hit {f : Form} {B : List Form} (h : f ∈ B) :
    ∃ D : List Form, D.length + 1 = B.length ∧ ∀ t, t ≠ f → t ∈ B → t ∈ D := by
  induction B with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons t ts ih =>
    rcases List.mem_cons.mp h with e|e
    · refine ⟨ts, rfl, fun z ne hz => ?_⟩
      exact (List.mem_cons.mp hz).resolve_left (fun eq => ne (eq.trans e.symm))
    · obtain ⟨D, len, mem⟩ := ih e
      refine ⟨t :: D, congrArg Nat.succ len, fun z ne hz => ?_⟩
      exact List.mem_cons.mpr ((List.mem_cons.mp hz).imp_right (mem z ne))

theorem tally {A B : List Form} (h : A.Nodup) (sub : A ⊆ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨D, len, mem⟩ := take_hit (sub (List.mem_cons_self ..))
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp h
    rw [← len]
    apply Nat.succ_le_succ
    apply ih rest
    intro z hz
    exact mem z (fun e => fresh (e ▸ hz)) (sub (List.mem_cons_of_mem _ hz))

def trials : Nat → List Nat
  | 0 => []
  | n + 1 => n :: trials n

theorem trials_spec (n : Nat) :
    (trials n).length = n ∧ (trials n).Nodup ∧ ∀ i ∈ trials n, i < n := by
  induction n with
  | zero => exact ⟨rfl, .nil, fun _ hi => False.elim (List.not_mem_nil hi)⟩
  | succ n ih =>
    obtain ⟨len, nodup, lt⟩ := ih
    refine ⟨congrArg Nat.succ len, List.nodup_cons.mpr
      ⟨fun h => Nat.lt_irrefl n (lt n h), nodup⟩, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (lt _ hi)

theorem escape {p : Term} (hp : ¬ p ≃ₛ c) (x : Term) (L : List Term) :
    ∃ n, n ≤ 2 * L.length ∧ Visible L (shifted x p n) := by
  let ns := trials (2 * L.length + 1)
  let A := ns.map (fun n => normal (shifted x p n))
  let B := L.map normal ++ L.map (fun y => normal (mirror y))
  have hn : A.Nodup := distinct_visits hp x (trials_spec _).2.1
  have out : ∃ n ∈ ns, normal (shifted x p n) ∉ B := by
    apply Decidable.byContradiction
    intro fail
    have sub : A ⊆ B := by
      intro z hz
      obtain ⟨n, hn', rfl⟩ := List.mem_map.mp hz
      exact Decidable.byContradiction (fun ne => fail ⟨n, hn', ne⟩)
    have le := tally hn sub
    simp only [A, B, ns, List.length_map, (trials_spec _).1, List.length_append,
      Nat.two_mul] at le
    exact Nat.not_succ_le_self _ le
  obtain ⟨n, hn', outside⟩ := out
  refine ⟨n, Nat.le_of_lt_succ ((trials_spec _).2.2 n hn'), ?_⟩
  intro y hy e
  apply outside
  apply List.mem_append.mpr
  rcases e with e|e
  · exact .inl (List.mem_map.mpr ⟨y, hy, ((normal_iff _ _).mp e).symm⟩)
  · exact .inr (List.mem_map.mpr ⟨y, hy, ((normal_iff _ _).mp e).symm⟩)

/-- Generic form used also for the proposition that a finite expression exists. -/
theorem repair_reflections {R : Type} {f : Term → R} (hf : Respects f)
    (vw : ¬ v ≃ₛ w) (hv : Like f v) (hw : Like f w) {L : List Term}
    (hs : ∀ x, Visible L x → f (x ◇ u) = f (mirror x ◇ u)) : Like f u := by
  have period := jump_period hf hv hw
  apply (reflection f u).mpr
  intro z
  obtain ⟨n, _, visible⟩ := escape (jump_nontrivial vw) z L
  have e := shifted_record hf period z n
  exact (congrFun e u).symm.trans
    ((hs _ visible).trans (congrFun (record_mirror hf e) u))

theorem repair (hq : Respects q) (hr : Respects r) (vw : ¬ v ≃ₛ w)
    (hv : Intact q r v) (hw : Intact q r w) {L : List Term}
    (hs : Survives q r u L) : Intact q r u :=
  (intact_iff _ _ _).mpr (repair_reflections (delta_respects hq hr)
    vw ((intact_iff _ _ _).mp hv) ((intact_iff _ _ _).mp hw)
    (fun x vis => (equal_bit _ _ _ _).mp (hs x vis)))

theorem repair_all {s : Term → Prop} (ht : Tells s)
    (hq : Respects q) (hr : Respects r) (vw : ¬ v ≃ₛ w)
    (hv : Intact q r v) (hw : Intact q r w)
    (hs : ∀ t, s t → ∃ L, Survives q r t L) : ∀ t, Intact q r t := by
  apply (recovers_iff s).mpr ht q r hq hr
  intro t h
  obtain ⟨_, ok⟩ := hs t h
  exact repair hq hr vw hv hw ok

/-- The one-point reader hides all but one unordered comparison at each
    other setting. -/
def point (u z : Term) : Bool := decide (normal z = normal u)

theorem point_ok (u : Term) : Respects (point u) := by
  intro x y e
  unfold point
  rw [(normal_iff _ _).mp e]

theorem point_at (u z : Term) : point u z = true ↔ z ≃ₛ u := by
  rw [point, decide_eq_true_iff, normal_iff]

theorem point_input (u v x : Term) : point u (x ◇ v) = true ↔ x ≃ₛ u ◇ mirror v := by
  rw [point_at]
  exact ⟨fun h => cancel (h.trans (place u v).symm),
    fun h => (Eqv.pair h (.refl _)).trans (place u v)⟩

theorem offset_zero (u v : Term) : u ◇ mirror v ≃ₛ c ↔ u ≃ₛ v := by
  exact ⟨fun e => cancel (e.trans (opposite v).symm),
    fun e => (Eqv.pair e (.refl _)).trans (opposite v)⟩

theorem point_intact (u : Term) : Intact (point u) blank u := by
  intro x
  have eq : point u (x ◇ u) = point u (mirror x ◇ u) := by
    apply Bool.eq_iff_iff.mpr
    rw [point_input, point_input]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (mirror_congr (h.trans (opposite u))).trans (opposite u).symm
    · have k := mirror_congr (h.trans (opposite u))
      rw [reverse_twice] at k
      exact k.trans (opposite u).symm
  unfold bit blank
  rw [eq]
  cases point u (mirror x ◇ u) <;> rfl

theorem point_survives (u v : Term) :
    Survives (point u) blank v [u ◇ mirror v] := by
  intro z hv
  have hn := hv _ (List.mem_cons_self ..)
  have hl : point u (z ◇ v) ≠ true := fun h => hn (.inl ((point_input _ _ _).mp h))
  have hr : point u (mirror z ◇ v) ≠ true := by
    intro h
    have e := mirror_congr ((point_input _ _ _).mp h)
    rw [reverse_twice] at e
    exact hn (.inr e)
  unfold bit blank
  rw [Bool.not_eq_true _ |>.mp hl, Bool.not_eq_true _ |>.mp hr]

theorem point_missing (uv : ¬ u ≃ₛ v) :
    bit (point u) v (u ◇ mirror v) ≠ bit blank v (u ◇ mirror v) := by
  let d := u ◇ mirror v
  have h1 : point u (d ◇ v) = true := (point_input _ _ _).mpr (.refl d)
  have h2 : point u (mirror d ◇ v) ≠ true := by
    intro h
    exact uv ((offset_zero u v).mp ((fixed d).mp ((point_input _ _ _).mp h).symm))
  unfold bit blank
  rw [h1, Bool.not_eq_true _ |>.mp h2]
  decide

theorem point_exact (u v x : Term) :
    bit (point u) v x ≠ bit blank v x ↔ ¬ u ≃ₛ v ∧ SameTest x (u ◇ mirror v) := by
  constructor
  · intro h
    refine ⟨fun e => ?_, ?_⟩
    · exact h ((bit_congr (point_ok u) e.symm (.refl x)).trans (point_intact u x))
    · let d := u ◇ mirror v
      letI : Decidable (SameTest x d) :=
        decidable_of_iff (normal x = normal d ∨ normal x = normal (mirror d))
          (or_congr (normal_iff _ _).symm (normal_iff _ _).symm)
      apply Decidable.byContradiction
      intro h'
      apply h
      apply point_survives
      intro y hy
      rw [List.mem_singleton] at hy
      exact hy.symm ▸ h'
  · rintro ⟨e, h⟩ k
    exact point_missing e ((bit_same (point_ok u) (.refl v) h).symm.trans k)

theorem point_failure (u : Term) : ¬ ∀ v, Intact (point u) blank v := by
  intro h
  have ne : ¬ u ≃ₛ a ◇ u := fun e =>
    distinct_letters.2.2 (cancel (e.symm.trans (first_neutral u).symm))
  exact point_missing ne (h _ _)

/- A schedule contains one representative per setting. A valid mask contains
   one representative per deleted nontrivial unordered input on that row. -/
abbrev Schedule := List Term
abbrev Mask := Term → List Term

def Distinct (s : Schedule) : Prop := s.Pairwise (fun u v => ¬ u ≃ₛ v)

def Valid (s : Schedule) (m : Mask) : Prop :=
  ∀ v, v ∈ s → (m v).Pairwise (fun x y => ¬ SameTest x y) ∧
    (∀ x, x ∈ m v → ¬ x ≃ₛ c)

def cost (m : Mask) : Schedule → Nat
  | [] => 0
  | t :: ts => (m t).length + cost m ts

def Restores (s : Schedule) (m : Mask) : Prop :=
  ∀ q r : Reader, Respects q → Respects r →
    (∀ t, t ∈ s → Survives q r t (m t)) → ∀ u, Intact q r u

def Protects (s : Schedule) (k : Nat) : Prop :=
  ∀ m, Valid s m → cost m s ≤ k → Restores s m

variable {s : Schedule} {m : Mask} {k : Nat}

theorem clean_one (h : cost m s < s.length) : ∃ v, v ∈ s ∧ m v = [] := by
  induction s with
  | nil => simp at h
  | cons v vs ih =>
    rw [List.length_cons, cost] at h
    cases hv : m v with
    | nil => exact ⟨v, List.mem_cons_self .., hv⟩
    | cons z zs =>
      have hp : 1 ≤ (m v).length := by rw [hv]; exact Nat.succ_le_succ (Nat.zero_le _)
      have e1 := Nat.add_le_add_right hp (cost m vs)
      rw [Nat.one_add] at e1
      obtain ⟨w, hw, e⟩ := ih (Nat.lt_of_succ_lt_succ (Nat.lt_of_le_of_lt e1 h))
      exact ⟨w, List.mem_cons_of_mem _ hw, e⟩

theorem clean_two (hd : Distinct s) (h : cost m s + 2 ≤ s.length) :
    ∃ v, v ∈ s ∧ m v = [] ∧ ∃ w, w ∈ s ∧ m w = [] ∧ ¬ v ≃ₛ w := by
  induction s with
  | nil => simp at h
  | cons v vs ih =>
    rw [List.length_cons, cost] at h
    obtain ⟨hv, hvs⟩ := List.pairwise_cons.mp hd
    cases e : m v with
    | nil =>
      rw [e, List.length_nil, Nat.zero_add] at h
      obtain ⟨w, hw, ew⟩ := clean_one (m := m) (s := vs) (Nat.le_of_succ_le_succ h)
      exact ⟨v, List.mem_cons_self .., e, w, List.mem_cons_of_mem _ hw, ew, hv w hw⟩
    | cons t ts =>
      have hp : 1 ≤ (m v).length := by rw [e]; exact Nat.succ_le_succ (Nat.zero_le _)
      have e1 := Nat.add_le_add_right hp (cost m vs)
      rw [Nat.one_add] at e1
      have e2 := Nat.le_trans (Nat.add_le_add_right e1 2) h
      obtain ⟨z, hz, ez, w, hw, ew, ne⟩ := ih hvs (Nat.le_of_succ_le_succ e2)
      exact ⟨z, List.mem_cons_of_mem _ hz, ez, w, List.mem_cons_of_mem _ hw, ew, ne⟩

theorem budget_suffices (hd : Distinct s) (ht : Tells (fun t => t ∈ s))
    (h : cost m s + 2 ≤ s.length) : Restores s m := by
  obtain ⟨v, hv, ev, w, hw, ew, ne⟩ := clean_two hd h
  intro q r hq hr kept
  have clean (t) (h : t ∈ s) (e : m t = []) : Intact q r t := by
    intro z
    apply kept t h
    simp [Visible, e]
  exact repair_all ht hq hr ne (clean _ hv ev) (clean _ hw ew)
    (fun t h => ⟨m t, kept t h⟩)

def spikes (u v : Term) : List Term :=
  if normal u = normal v then [] else [u ◇ mirror v]

theorem spikes_valid (s : Schedule) (u : Term) : Valid s (spikes u) := by
  intro v _
  unfold spikes
  split
  · simp
  · rename_i neq
    have hn : ¬ u ◇ mirror v ≃ₛ c :=
      fun h => neq ((normal_iff _ _).mp ((offset_zero _ _).mp h))
    simp [hn]

theorem spikes_cost (hd : Distinct (u :: s)) : cost (spikes u) (u :: s) = s.length := by
  have tail (ts : Schedule) (h : ∀ t, t ∈ ts → ¬ u ≃ₛ t) :
      cost (spikes u) ts = ts.length := by
    induction ts with
    | nil => rfl
    | cons v vs ih =>
      have e : normal u ≠ normal v := fun e =>
        h v (List.mem_cons_self ..) ((normal_iff _ _).mpr e)
      rw [cost, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
      simp [spikes, e, Nat.add_comm]
  rw [cost, tail _ (List.pairwise_cons.mp hd).1]
  simp [spikes]

theorem spikes_fail (s : Schedule) (u : Term) : ¬ Restores s (spikes u) := by
  intro h
  apply point_failure u
  apply h (point u) blank (point_ok u) one_answer.1
  intro v _
  unfold spikes
  split
  · rename_i e
    intro z _
    exact (bit_congr (point_ok u) ((normal_iff _ _).mpr e).symm (.refl z)).trans
      (point_intact u z)
  · exact point_survives u v

theorem no_loss_necessary (h : Protects s k) : Tells (fun t => t ∈ s) := by
  apply (recovers_iff _).mp
  intro q r hq hr all
  have zero : cost (fun _ => []) s = 0 := by
    clear all h
    induction s <;> simp_all [cost]
  exact h (fun _ => []) (by simp [Valid]) (by rw [zero]; exact Nat.zero_le k) q r hq hr
    (fun t ht z _ => all t ht z)

theorem threshold (hd : Distinct s) (k : Nat) :
    Protects s k ↔ Tells (fun t => t ∈ s) ∧ k + 2 ≤ s.length := by
  constructor
  · intro h
    have ht := no_loss_necessary h
    refine ⟨ht, ?_⟩
    cases s with
    | nil => exact False.elim (empty_fails (by simpa using ht))
    | cons u ts =>
      have expensive : ¬ cost (spikes u) (u :: ts) ≤ k :=
        fun e => spikes_fail _ _ (h (spikes u) (spikes_valid _ _) e)
      rw [spikes_cost hd] at expensive
      rw [List.length_cons]
      exact Nat.succ_le_succ (Nat.lt_of_not_ge expensive)
  · rintro ⟨ht, le⟩ m _ hm
    exact budget_suffices hd ht (Nat.le_trans (Nat.add_le_add_right hm 2) le)

theorem anchored_threshold (hd : Distinct s) (hu : u ∈ s) (k : Nat) :
    Protects s k ↔ Span (fun t => t ∈ s) u a ∧ k + 2 ≤ s.length := by
  rw [threshold hd, settings_iff (s := fun t => t ∈ s) hu]

theorem pair_threshold (uv : ¬ u ≃ₛ v) (k : Nat) :
    Protects [u, v] k ↔ Adjacent u v ∧ k = 0 := by
  have hd : Distinct [u, v] := by simp [Distinct, uv]
  have e : (fun t => t ∈ [u, v]) = PairOf u v := by
    funext t
    simp [PairOf]
  rw [threshold hd, e, two_settings]
  simp

/- Finite reconstruction for each fixed mask. A certificate is independent of
   the unknown reader. The empty XOR gives a trivial comparison at no cost. -/
abbrev Entry := Term × Term

def Available (s : Schedule) (m : Mask) (e : Entry) : Prop :=
  e.1 ∈ s ∧ Visible (m e.1) e.2 ∧ ¬ e.2 ≃ₛ c

def evaluate (q : Reader) : List Entry → Bool
  | [] => false
  | e :: es => xor (bit q e.1 e.2) (evaluate q es)

def Formula (s : Schedule) (m : Mask) (x y : Term) : Prop :=
  ∃ es : List Entry, (∀ e, e ∈ es → Available s m e) ∧
    ∀ q : Reader, Respects q → xor (q x) (q y) = evaluate q es

theorem formula_self (s : Schedule) (m : Mask) (x : Term) : Formula s m x x := by
  refine ⟨[], by simp, fun q _ => ?_⟩
  cases q x <;> rfl

theorem formula_congr (z : Term) (h : x ≃ₛ y) : Formula s m z x ↔ Formula s m z y := by
  unfold Formula
  apply exists_congr
  intro es
  apply and_congr_right
  intro _
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  rw [hq x y h]

theorem xor_step (b₀ b₁ b₂ : Bool) : xor b₀ b₂ = xor (xor b₁ b₂) (xor b₀ b₁) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> rfl

theorem extend {z : Term} {e : Entry} (ok : Available s m e)
    (edge : ∀ q : Reader, bit q e.1 e.2 = xor (q x) (q y))
    (h : Formula s m z x) : Formula s m z y := by
  obtain ⟨es, good, f⟩ := h
  refine ⟨e :: es, ?_, fun q hq => ?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ok
    · exact good j hj
  · rw [evaluate, edge q, ← f q hq, ← xor_step]

theorem formula_edge (z : Term) (hu : u ∈ s) (hx : Visible (m u) x) :
    Formula s m z (x ◇ u) ↔ Formula s m z (mirror x ◇ u) := by
  by_cases h : normal x = normal c
  · exact formula_congr z (.pair ((fixed x).mpr ((normal_iff _ _).mpr h)) (.refl u))
  have ok : Available s m (u, x) := ⟨hu, hx, fun e => h ((normal_iff _ _).mp e)⟩
  refine ⟨extend ok (fun _ => rfl), extend ok (fun t => ?_)⟩
  change xor (t (x ◇ u)) (t (mirror x ◇ u)) = _
  cases t (x ◇ u) <;> cases t (mirror x ◇ u) <;> rfl

/-- Direct construction in the sense of existence of a finite XOR formula
    given generation and the numerical budget. The argument works on the
    proposition of having a formula and needs no decision oracle for it. -/
theorem reconstruct (hd : Distinct s) (hu : u ∈ s)
    (gen : Span (fun t => t ∈ s) u a) (le : cost m s + 2 ≤ s.length)
    (t x : Term) : Formula s m (x ◇ t) (mirror x ◇ t) := by
  let z := x ◇ t
  let f := Formula s m z
  have hf : Respects f := fun _ _ e => propext (formula_congr z e)
  have known (y) (hy : y ∈ s) (p) (vis : Visible (m y) p) :
      f (p ◇ y) = f (mirror p ◇ y) := propext (formula_edge z hy vis)
  have clean (y) (hy : y ∈ s) (e : m y = []) : Like f y :=
    (reflection f y).mpr (fun p => known y hy p (by simp [e, Visible]))
  obtain ⟨v, hv, ev, w, hw, ew, ne⟩ := clean_two hd le
  have all (y) (hy : y ∈ s) : Like f y :=
    repair_reflections hf ne (clean _ hv ev) (clean _ hw ew) (known y hy)
  have complete := sufficient hf hu gen all
  have here : Like f t := fun p q => complete p q t
  exact Eq.mp ((reflection f t).mp here x) (formula_self s m z)

/-- The converse extraction for an arbitrary restoring mask uses classical
    decidability of the unbounded formula predicate. -/
theorem formula_required (h : Restores s m) (u x : Term) :
    Formula s m (x ◇ u) (mirror x ◇ u) := by
  classical
  let mark : Reader := fun z => decide (Formula s m (x ◇ u) z)
  have same : Respects mark := by
    intro p t e
    unfold mark
    simp only [formula_congr (s := s) (m := m) (x ◇ u) e]
  have agree : ∀ t, t ∈ s → Survives mark blank t (m t) := by
    intro t ht y hy
    have eq : mark (y ◇ t) = mark (mirror y ◇ t) := by
      unfold mark
      simp only [formula_edge (x ◇ u) ht hy]
    unfold bit blank
    rw [eq]
    cases mark (mirror y ◇ t) <;> rfl
  have eq := h mark blank same one_answer.1 agree u x
  have lit : mark (x ◇ u) = true := decide_eq_true (formula_self s m _)
  unfold bit blank at eq
  rw [lit] at eq
  have lit' : mark (mirror x ◇ u) = true := by
    cases he : mark (mirror x ◇ u)
    · rw [he] at eq
      cases eq
    · rfl
  exact of_decide_eq_true lit'

theorem formula_iff (s : Schedule) (m : Mask) :
    Restores s m ↔ ∀ u x, Formula s m (x ◇ u) (mirror x ◇ u) := by
  refine ⟨formula_required, ?_⟩
  intro certificates t z ht hz same u x
  obtain ⟨es, good, f⟩ := certificates u x
  have evals (l : List Entry) (ok : ∀ e, e ∈ l → Available s m e) :
      evaluate t l = evaluate z l := by
    induction l with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨hu, visible, _⟩ := ok e (List.mem_cons_self ..)
      rw [evaluate, evaluate, same _ hu _ visible, ih (fun j hj => ok j (List.mem_cons_of_mem _ hj))]
  exact (f t ht).trans ((evals es good).trans (f z hz).symm)

/- A separate witness for any specified nontrivial comparison in a neighbouring
   pair. The recurrence on written runs uses no integer coordinate dictionary. -/
def flipForm : Form → Form
  | .mid => .mid
  | .pos r => .neg r
  | .neg r => .pos r

theorem flip_normal (x : Term) : normal (mirror x) = flipForm (normal x) := by
  have rev (t : Form) : mirror (showForm t) = showForm (flipForm t) := by
    cases t with
    | mid => rfl
    | pos r => exact mirror_run a r
    | neg r => exact mirror_run b r
  rw [(normal_iff _ _).mp (mirror_congr (reduces x)), rev, normal_show]

def pulse (z : Term) (r : Run) : Bool :=
  decide (normal z = Form.pos r ∨ normal z = Form.neg r)

def level (z : Term) : Run → Bool
  | .tip => false
  | .more .tip => pulse z .tip
  | .more (.more r) => xor (pulse z (.more r)) (level z r)

def shade (z : Term) : Form → Bool
  | .mid => false
  | .pos r | .neg r => level z r

def probe (v z : Term) : Reader := fun t => shade z (normal (t ◇ mirror v))

theorem probe_ok (v z : Term) : Respects (probe v z) := by
  intro x y h
  unfold probe
  rw [(normal_iff _ _).mp (Eqv.pair h (.refl (mirror v)))]

theorem probe_intact (v z : Term) : Intact (probe v z) blank v := by
  intro x
  have h (t : Form) : shade z (flipForm t) = shade z t := by cases t <;> rfl
  unfold bit probe blank
  rw [(normal_iff _ _).mp (undo_common x v),
      (normal_iff _ _).mp (undo_common (mirror x) v), flip_normal, h]
  cases shade z (normal x) <;> rfl

theorem pulse_up (z : Term) (r : Run) :
    xor (shade z (up (.pos r))) (shade z (down (.pos r))) = pulse z r := by
  cases r with
  | tip =>
    change xor (pulse z .tip) false = _
    cases pulse z .tip <;> rfl
  | more r =>
    change xor (xor (pulse z (.more r)) (level z r)) (level z r) = _
    cases pulse z (.more r) <;> cases level z r <;> rfl

theorem pulse_down (z : Term) (r : Run) :
    xor (shade z (up (.neg r))) (shade z (down (.neg r))) = pulse z r := by
  have e (i j : Bool) : xor i j = xor j i := by cases i <;> cases j <;> rfl
  rw [e]
  cases r with
  | tip => exact pulse_up z .tip
  | more r => exact pulse_up z (.more r)

theorem single_pulse {z : Term} (hz : ¬ z ≃ₛ c) (x : Term) :
    xor (shade z (up (normal x))) (shade z (down (normal x))) ≠ false ↔ SameTest x z := by
  rw [SameTest, normal_iff, normal_iff, flip_normal]
  have hn : normal z ≠ Form.mid := fun e => hz ((normal_iff _ _).mpr e)
  cases nx : normal x with
  | mid =>
    change xor false false ≠ false ↔ _
    cases nz : normal z <;> simp_all [flipForm]
  | pos r =>
    rw [pulse_up]
    cases nz : normal z <;> simp [pulse, nz, flipForm, eq_comm]
  | neg r =>
    rw [pulse_down]
    cases nz : normal z <;> simp [pulse, nz, flipForm, eq_comm]

theorem moved {d : Term} (h : w ≃ₛ v ◇ d) (x : Term) :
    (x ◇ w) ◇ mirror v ≃ₛ x ◇ d :=
  (Eqv.pair ((Eqv.pair (.refl x) (h.trans (.swap _ _))).trans
    (Eqv.assoc _ _ _).symm) (.refl _)).trans (undo_common _ _)

theorem probe_exact {z : Term} (h : Adjacent v w) (hz : ¬ z ≃ₛ c) (x : Term) :
    bit (probe v z) w x ≠ bit blank w x ↔ SameTest x z := by
  have hu (t : Form) : shade z (up (flipForm t)) = shade z (down t) := by
    cases t with
    | mid => rfl
    | neg r => rfl
    | pos r => cases r <;> rfl
  have hd (t : Form) : shade z (down (flipForm t)) = shade z (up t) := by
    cases t with
    | mid => rfl
    | pos r => rfl
    | neg r => cases r <;> rfl
  unfold bit probe blank
  rcases h with e|e
  · rw [(normal_iff _ _).mp (moved e x), (normal_iff _ _).mp (moved e (mirror x))]
    change xor (shade z (up (normal x))) (shade z (up (normal (mirror x)))) ≠ false ↔ _
    rw [flip_normal, hu, single_pulse hz]
  · rw [(normal_iff _ _).mp (moved e x), (normal_iff _ _).mp (moved e (mirror x))]
    change xor (shade z (down (normal x))) (shade z (down (normal (mirror x)))) ≠ false ↔ _
    have swap (i j : Bool) : xor i j = xor j i := by cases i <;> cases j <;> rfl
    rw [flip_normal, hd, swap, single_pulse hz]

theorem adjacent_reverse (h : Adjacent v w) : Adjacent w v := by
  rcases h with e|e
  · exact .inr ((undo_common v a).symm.trans (.pair e.symm (.refl _)))
  · exact .inl ((undo_common v b).symm.trans (.pair e.symm (.refl _)))

theorem full_needed (h : Restores s m) : Tells (fun t => t ∈ s) :=
  (recovers_iff _).mp (fun _ _ hq hr every =>
    h _ _ hq hr (fun t ht x _ => every t ht x))

theorem indispensable (h : Adjacent v w) (rows : ∀ t, t ∈ s → t = v ∨ t = w)
    {z : Term} (hz : ¬ z ≃ₛ c) (lost : z ∈ m w) : ¬ Restores s m := by
  intro restored
  have visible : ∀ t, t ∈ s → Survives (probe v z) blank t (m t) := by
    intro t ht x hx
    rcases rows t ht with rfl|rfl
    · exact probe_intact _ _ x
    · exact Decidable.byContradiction (fun e => hx z lost ((probe_exact h hz x).mp e))
  have agrees := restored (probe v z) blank (probe_ok _ _) one_answer.1 visible
  exact (probe_exact h hz z).mpr (.inl (.refl z)) (agrees w z)

theorem pair_mask (u v : Term) (hm : Valid [u, v] m) :
    Restores [u, v] m ↔ Adjacent u v ∧ m u = [] ∧ m v = [] := by
  have e : (fun t => t ∈ [u, v]) = PairOf u v := by
    funext t
    simp [PairOf]
  constructor
  · intro restored
    have ht := full_needed restored
    rw [e, two_settings] at ht
    refine ⟨ht, ?_, ?_⟩
    · cases hu : m u with
      | nil => rfl
      | cons z zs =>
        have lost : z ∈ m u := by simp [hu]
        exact False.elim (indispensable (adjacent_reverse ht)
          (s := [u, v]) (by simp [or_comm]) ((hm u (by simp)).2 z lost) lost restored)
    · cases hv : m v with
      | nil => rfl
      | cons z zs =>
        have lost : z ∈ m v := by simp [hv]
        exact False.elim (indispensable ht
          (s := [u, v]) (by simp) ((hm v (by simp)).2 z lost) lost restored)
  · rintro ⟨h, hu, hv⟩ q r hq hr data
    have ht : Tells (fun t => t ∈ [u, v]) := by rw [e, two_settings]; exact h
    apply (recovers_iff _).mpr ht q r hq hr
    intro t ht x
    apply data t ht
    simp at ht
    rcases ht with rfl|rfl <;> simp [Visible, *]

end Splitting.Marks
