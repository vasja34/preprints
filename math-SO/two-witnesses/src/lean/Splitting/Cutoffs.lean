import Std

/-!
Two chains of depths 1 through h share their member at depth 1.
This module counts truth profiles under explicit order and coverage hypotheses.
The predicates are extended by false outside that range.
-/
namespace Splitting.Actions.Cutoffs

abbrev Profile := Bool → Nat → Prop
abbrev Pair := Nat × Nat

def Downward (h : Nat) (P : Profile) : Prop :=
  (P true 1 ↔ P false 1) ∧
  (∀ s i, P s i → 0 < i ∧ i ≤ h) ∧
  ∀ s i j, 0 < i → i ≤ j → P s j → P s i

/-- A success reaches the other chain at the same depth or its own chain at the top. -/
def Coverage (h : Nat) (P : Profile) : Prop :=
  ∀ s b, P s b → P (!s) b ∨ P s h

def Single (h : Nat) (P : Profile) : Prop :=
  Downward h P ∧ Coverage h P

def Bounds (h : Nat) (c : Pair) : Prop :=
  (c.1 = 0 ∧ c.2 = 0) ∨ (0 < c.1 ∧ c.1 ≤ h ∧ 0 < c.2 ∧ c.2 ≤ h)

def cut (c : Pair) : Profile :=
  fun s i => 0 < i ∧ i ≤ (if s then c.1 else c.2)

def meet (P Q : Profile) : Profile := fun s i => P s i ∧ Q s i

theorem interval (P : Nat → Prop)
    (down : ∀ i j, 0 < i → i ≤ j → P j → P i)
    (h : Nat) (bound : ∀ i, P i → 0 < i ∧ i ≤ h) :
    ∃ r, r ≤ h ∧ ∀ i, P i ↔ 0 < i ∧ i ≤ r := by
  induction h with
  | zero =>
    refine ⟨0, Nat.le_refl _, fun i => ⟨bound i, ?_⟩⟩
    omega
  | succ n ih =>
    by_cases top : P (n + 1)
    · exact ⟨_, Nat.le_refl _, fun i =>
        ⟨bound i, fun k => down i _ k.1 k.2 top⟩⟩
    · have short (i : Nat) (hi : P i) : 0 < i ∧ i ≤ n := by
        have b := bound i hi
        have ne : i ≠ n + 1 := fun e => top (e ▸ hi)
        omega
      obtain ⟨r, hr, ok⟩ := ih short
      exact ⟨r, Nat.le_succ_of_le hr, ok⟩

theorem cut_down {h : Nat} {c : Pair} (ok : Bounds h c) : Downward h (cut c) := by
  unfold Bounds at ok
  refine ⟨?_, ?_, ?_⟩
  · simp [cut]
    omega
  · intro s i hi
    cases s <;> simp [cut] at hi <;> omega
  · intro s i j pos le hj
    exact ⟨pos, Nat.le_trans le hj.2⟩

theorem down_iff (h : Nat) (P : Profile) :
    Downward h P ↔ ∃ c, Bounds h c ∧ P = cut c := by
  constructor
  · rintro ⟨shared, bound, down⟩
    obtain ⟨r, hr, right⟩ := interval (P true) (down true) h (bound true)
    obtain ⟨l, hl, left⟩ := interval (P false) (down false) h (bound false)
    have atOne := (right 1).symm.trans (shared.trans (left 1))
    refine ⟨(r, l), ?_, ?_⟩
    · simp only [Bounds]
      omega
    · funext s i
      cases s
      · exact propext (left i)
      · exact propext (right i)
  · rintro ⟨c, b, rfl⟩
    exact cut_down b

theorem cut_injective : Function.Injective cut := by
  intro c d eq
  have recover (r l : Nat) (k : ∀ i, (0 < i ∧ i ≤ r) ↔ (0 < i ∧ i ≤ l)) : r = l := by
    have u := k r
    have v := k l
    omega
  exact Prod.ext
    (recover _ _ fun i => Iff.of_eq (congrFun (congrFun eq true) i))
    (recover _ _ fun i => Iff.of_eq (congrFun (congrFun eq false) i))

theorem unique_cut {h : Nat} {P : Profile} (p : Downward h P) :
    ∃ c : Pair, Bounds h c ∧ P = cut c ∧ ∀ d, P = cut d → d = c := by
  obtain ⟨c, b, e⟩ := (down_iff _ _).mp p
  exact ⟨c, b, e, fun _ k => cut_injective (k.symm.trans e)⟩

theorem coverage_iff {h : Nat} {c : Pair} (ok : Bounds h c) :
    Coverage h (cut c) ↔ c.1 = c.2 ∨ max c.1 c.2 = h := by
  unfold Bounds at ok
  constructor
  · intro cover
    have r := cover true c.1
    have l := cover false c.2
    simp [cut] at r l
    omega
  · intro shape s b hb
    cases s <;> simp [cut] at hb ⊢ <;> omega

theorem single_iff (h : Nat) (P : Profile) :
    Single h P ↔ ∃ c, (Bounds h c ∧ (c.1 = c.2 ∨ max c.1 c.2 = h)) ∧ P = cut c := by
  constructor
  · rintro ⟨down, cover⟩
    obtain ⟨c, bound, rfl⟩ := (down_iff _ _).mp down
    exact ⟨c, ⟨bound, (coverage_iff bound).mp cover⟩, rfl⟩
  · rintro ⟨c, ⟨bound, shape⟩, rfl⟩
    exact ⟨cut_down bound, (coverage_iff bound).mpr shape⟩

theorem single_cut {h r l : Nat} (ok : Bounds h (r, l))
    (shape : r = l ∨ max r l = h) : Single h (cut (r, l)) :=
  ⟨cut_down ok, (coverage_iff ok).mpr shape⟩

theorem meet_down {h : Nat} {P Q : Profile} (p : Downward h P) (q : Downward h Q) :
    Downward h (meet P Q) :=
  ⟨and_congr p.1 q.1, fun s i e => p.2.1 s i e.1,
    fun s i j hi le e => ⟨p.2.2 s i j hi le e.1, q.2.2 s i j hi le e.2⟩⟩

/-- The first factor uses equal cutoffs. For a nonempty profile the second reaches the top. -/
theorem two_tests (h : Nat) (P : Profile) :
    Downward h P ↔ ∃ U V, Single h U ∧ Single h V ∧
      (∀ i, U true i ↔ U false i) ∧ P = meet U V := by
  constructor
  · intro down
    obtain ⟨⟨r, l⟩, bound, rfl⟩ := (down_iff _ _).mp down
    simp only [Bounds] at bound
    rcases bound with ⟨rfl, rfl⟩ | pos
    · have empty : Single h (cut (0, 0)) :=
        single_cut (.inl ⟨rfl, rfl⟩) (.inl rfl)
      refine ⟨_, _, empty, empty, fun _ => Iff.rfl, ?_⟩
      funext s i
      exact propext and_self_iff.symm
    · rcases Nat.le_total r l with le | le
      · refine ⟨cut (l, l), cut (r, h),
          single_cut (.inr ⟨pos.2.2.1, pos.2.2.2, pos.2.2.1, pos.2.2.2⟩) (.inl rfl),
          single_cut (.inr ⟨pos.1, pos.2.1, by omega, Nat.le_refl _⟩)
            (.inr (Nat.max_eq_right pos.2.1)), fun _ => Iff.rfl, ?_⟩
        funext s i
        apply propext
        cases s <;> simp [meet, cut] <;> omega
      · refine ⟨cut (r, r), cut (h, l),
          single_cut (.inr ⟨pos.1, pos.2.1, pos.1, pos.2.1⟩) (.inl rfl),
          single_cut (.inr ⟨by omega, Nat.le_refl _, pos.2.2.1, pos.2.2.2⟩)
            (.inr (Nat.max_eq_left pos.2.2.2)), fun _ => Iff.rfl, ?_⟩
        funext s i
        apply propext
        cases s <;> simp [meet, cut] <;> omega
  · rintro ⟨_, _, u, v, _, rfl⟩
    exact meet_down u.1 v.1

theorem first_gap (h : Nat) :
    (∃ P, Downward h P ∧ ¬ Coverage h P) ↔ 3 ≤ h := by
  constructor
  · rintro ⟨P, down, fail⟩
    obtain ⟨c, b, rfl⟩ := (down_iff _ _).mp down
    have ne := mt (coverage_iff b).mpr fail
    unfold Bounds at b
    omega
  · intro high
    have b : Bounds h (2, 1) := .inr ⟨by decide, by omega, by decide, by omega⟩
    refine ⟨_, cut_down b, fun k => ?_⟩
    have bad := (coverage_iff b).mp k
    simp only at bad
    omega

/- Enumerate the two edges of the square of positive cutoffs at height n+1.
   Their common corner is listed once, separately. -/
def left (n : Nat) : List Pair :=
  (List.range n).map fun i => (i + 1, n + 1)

def right (n : Nat) : List Pair :=
  (List.range n).map fun i => (n + 1, i + 1)

def rim (n : Nat) : List Pair :=
  (n + 1, n + 1) :: (left n ++ right n)

def allLabels : Nat → List Pair
  | 0 => [(0, 0)]
  | n + 1 => rim n ++ allLabels n

def diag (n : Nat) : List Pair :=
  (List.range (n + 1)).map fun i => (i, i)

def singleLabels : Nat → List Pair
  | 0 => [(0, 0)]
  | n + 1 => rim n ++ diag n

theorem keep_nodup {α β : Type} {f : α → β} (hf : Function.Injective f)
    {L : List α} (h : L.Nodup) : (L.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun h e => h (hf e)) h

theorem left_mem (n r l : Nat) :
    (r, l) ∈ left n ↔ 0 < r ∧ r ≤ n ∧ l = n + 1 := by
  simp only [left, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, eq⟩
    omega
  · intro k
    refine ⟨r - 1, ?_, ?_, ?_⟩ <;> omega

theorem right_mem (n r l : Nat) :
    (r, l) ∈ right n ↔ 0 < l ∧ l ≤ n ∧ r = n + 1 := by
  simp only [right, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, eq⟩
    omega
  · intro k
    refine ⟨l - 1, ?_, ?_, ?_⟩ <;> omega

theorem rim_mem (n : Nat) (c : Pair) :
    c ∈ rim n ↔ 0 < c.1 ∧ 0 < c.2 ∧ max c.1 c.2 = n + 1 := by
  rcases c with ⟨r, l⟩
  simp only [rim, List.mem_cons, List.mem_append, Prod.mk.injEq, left_mem, right_mem]
  omega

theorem rim_nodup (n : Nat) : (rim n).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [List.mem_append, left_mem, right_mem]
    omega
  · unfold left
    exact keep_nodup (fun _ _ e => Nat.succ.inj (Prod.mk.inj e).1) List.nodup_range
  · unfold right
    exact keep_nodup (fun _ _ e => Nat.succ.inj (Prod.mk.inj e).2) List.nodup_range
  · rintro ⟨r, l⟩ a b k eq
    subst b
    rw [left_mem] at a
    rw [right_mem] at k
    omega

theorem rim_len (n : Nat) : (rim n).length = 2 * n + 1 := by
  simp only [rim, left, right, List.length_cons, List.length_append, List.length_map,
    List.length_range]
  omega

theorem all_mem (h : Nat) (c : Pair) : c ∈ allLabels h ↔ Bounds h c := by
  induction h with
  | zero =>
    rcases c with ⟨r, l⟩
    simp only [allLabels, List.mem_singleton, Prod.mk.injEq, Bounds]
    omega
  | succ n ih =>
    rw [allLabels, List.mem_append, rim_mem, ih]
    unfold Bounds
    omega

theorem all_nodup (h : Nat) : (allLabels h).Nodup := by
  induction h with
  | zero => simp [allLabels]
  | succ n ih =>
    refine List.nodup_append.mpr ⟨rim_nodup n, ih, ?_⟩
    intro a ha b hb e
    subst b
    rw [rim_mem] at ha
    rw [all_mem, Bounds] at hb
    omega

theorem all_len (h : Nat) : (allLabels h).length = h * h + 1 := by
  induction h with
  | zero => rfl
  | succ n ih =>
    rw [allLabels, List.length_append, rim_len, ih, Nat.succ_mul n (n + 1), Nat.mul_succ n n]
    omega

theorem diag_mem (n : Nat) (c : Pair) :
    c ∈ diag n ↔ c.1 = c.2 ∧ c.1 ≤ n := by
  rcases c with ⟨r, l⟩
  simp only [diag, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, eq⟩
    omega
  · intro k
    refine ⟨r, ?_, rfl, ?_⟩ <;> omega

theorem single_mem (h : Nat) (c : Pair) :
    c ∈ singleLabels h ↔ Bounds h c ∧ (c.1 = c.2 ∨ max c.1 c.2 = h) := by
  cases h with
  | zero =>
    rcases c with ⟨r, l⟩
    simp only [singleLabels, List.mem_singleton, Prod.mk.injEq, Bounds]
    omega
  | succ n =>
    rw [singleLabels, List.mem_append, rim_mem, diag_mem]
    unfold Bounds
    omega

theorem single_nodup (h : Nat) : (singleLabels h).Nodup := by
  cases h with
  | zero => simp [singleLabels]
  | succ n =>
    refine List.nodup_append.mpr ⟨rim_nodup n, ?_, ?_⟩
    · unfold diag
      exact keep_nodup (fun _ _ e => (Prod.mk.inj e).1) List.nodup_range
    · intro a ha b hb e
      subst b
      rw [rim_mem] at ha
      rw [diag_mem] at hb
      omega

theorem single_len {h : Nat} (pos : 0 < h) : (singleLabels h).length = 3 * h - 1 := by
  cases h with
  | zero => omega
  | succ n =>
    simp only [singleLabels, List.length_append, rim_len, diag, List.length_map,
      List.length_range]
    omega

/-- Each allowed truth predicate appears once in this finite list. -/
theorem all_count (h : Nat) :
    let L := (allLabels h).map cut
    L.Nodup ∧ L.length = h ^ 2 + 1 ∧ ∀ P, P ∈ L ↔ Downward h P := by
  refine ⟨keep_nodup cut_injective (all_nodup h), ?_, ?_⟩
  · simp only [List.length_map, Nat.pow_two, all_len]
  · intro P
    rw [List.mem_map, down_iff]
    simp only [all_mem]
    exact ⟨fun ⟨c, b, e⟩ => ⟨c, b, e.symm⟩, fun ⟨c, b, e⟩ => ⟨c, b, e.symm⟩⟩

theorem single_count {h : Nat} (pos : 0 < h) :
    let L := (singleLabels h).map cut
    L.Nodup ∧ L.length = 3 * h - 1 ∧ ∀ P, P ∈ L ↔ Single h P := by
  refine ⟨keep_nodup cut_injective (single_nodup h), ?_, ?_⟩
  · simp only [List.length_map, single_len pos]
  · intro P
    rw [List.mem_map, single_iff]
    simp only [single_mem]
    exact ⟨fun ⟨c, b, e⟩ => ⟨c, b, e.symm⟩, fun ⟨c, b, e⟩ => ⟨c, b, e.symm⟩⟩

theorem count_gap {h : Nat} (pos : 0 < h) :
    ((allLabels h).map cut).length - ((singleLabels h).map cut).length =
      (h - 1) * (h - 2) := by
  rw [(all_count h).2.1, (single_count pos).2.1, Nat.pow_two]
  cases h with
  | zero => omega
  | succ n =>
    cases n with
    | zero => decide
    | succ m =>
      rw [show m + 1 + 1 - 2 = m by omega]
      simp only [Nat.succ_mul, Nat.mul_succ, Nat.succ_sub_one]
      omega

/-- Truth patterns supplied by the depth test, the two choices of unit class,
    and the contradiction. This definition contains no arithmetic assertions. -/
def Menu (h : Nat) (P : Profile) : Prop :=
  P = cut (0, 0) ∨ ∃ k, 0 < k ∧ k ≤ h ∧
    (P = cut (k, k) ∨ P = cut (k, h) ∨ P = cut (h, k))

theorem menu_iff (h : Nat) (P : Profile) : Menu h P ↔ Single h P := by
  constructor
  · rintro (rfl | ⟨k, hk, le, rfl | rfl | rfl⟩)
    · exact single_cut (.inl ⟨rfl, rfl⟩) (.inl rfl)
    · exact single_cut (.inr ⟨hk, le, hk, le⟩) (.inl rfl)
    · exact single_cut (.inr ⟨hk, le, by omega, Nat.le_refl _⟩)
        (.inr (Nat.max_eq_right le))
    · exact single_cut (.inr ⟨by omega, Nat.le_refl _, hk, le⟩)
        (.inr (Nat.max_eq_left le))
  · intro ok
    obtain ⟨⟨r, l⟩, ⟨bound, shape⟩, rfl⟩ := (single_iff _ _).mp ok
    simp only [Bounds] at bound
    change r = l ∨ max r l = h at shape
    rcases bound with ⟨rfl, rfl⟩ | pos
    · exact .inl rfl
    right
    rcases shape with rfl | top
    · exact ⟨_, pos.1, pos.2.1, .inl rfl⟩
    rcases Nat.le_total r l with le | le
    · have eq : l = h := by omega
      subst l
      exact ⟨_, pos.1, pos.2.1, .inr (.inl rfl)⟩
    · have eq : r = h := by omega
      subst r
      exact ⟨_, pos.2.2.1, pos.2.2.2, .inr (.inr rfl)⟩

/-- Conditional passage from predicates realized by formulas to the two lists. -/
theorem transfer {h : Nat} (pos : 0 < h) (one two full : Profile → Prop)
    (first : ∀ P, one P → full P) (second : ∀ P, two P → full P)
    (arrows : ∀ P, full P → Downward h P)
    (coverage : ∀ P, one P → Coverage h P)
    (tests : ∀ P, Menu h P → one P)
    (separate : ∀ P Q, one P → one Q → two (meet P Q)) :
    (∀ P, one P ↔ P ∈ (singleLabels h).map cut) ∧
    (∀ P, two P ↔ P ∈ (allLabels h).map cut) ∧
    (∀ P, full P ↔ P ∈ (allLabels h).map cut) := by
  have realizeOne (P : Profile) (k : Single h P) : one P :=
    tests P ((menu_iff _ _).mpr k)
  have realize (P : Profile) (k : Downward h P) : two P := by
    obtain ⟨U, V, u, v, _, rfl⟩ := (two_tests _ _).mp k
    exact separate U V (realizeOne U u) (realizeOne V v)
  refine ⟨fun P => ?_, fun P => ?_, fun P => ?_⟩
  · rw [(single_count pos).2.2]
    exact ⟨fun p => ⟨arrows P (first P p), coverage P p⟩, realizeOne P⟩
  · rw [(all_count _).2.2]
    exact ⟨fun p => arrows P (second P p), realize P⟩
  · rw [(all_count _).2.2]
    exact ⟨arrows P, fun d => second P (realize P d)⟩

end Splitting.Actions.Cutoffs
