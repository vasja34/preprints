import Splitting.GlueActions

namespace Splitting.Gluing
open Splitting Splitting.Term Splitting.Marks Splitting.Panels

variable {I : Type} {D K : I → Term} {g x y z t : Term}
variable {U : I → MotionFamily} {P Q : MotionFamily} {J : Motion}

/-- Every operation commuting with the initial motions commutes with the
constructed ones. This lets us combine two independently built expressions. -/
def Follows (U : I → MotionFamily) (P : MotionFamily) : Prop :=
  ∀ h : Motion, (∀ i v, U i v ∘ h = h ∘ U i v) → ∀ v, P v ∘ h = h ∘ P v

def JointMoves (U : I → MotionFamily) : Prop :=
  ∀ i j v w, U i v ∘ U j w = U j w ∘ U i v

structure Built (g : Term) (K : I → Term) (U : I → MotionFamily)
    (J : Motion) (z : Term) (P : MotionFamily) : Prop where
  powers : Powers P
  over : ∀ s, Covers (across (act (act g z) s)) (P s)
  invert : ∀ s, J ∘ P s = P (mirror s) ∘ J
  follows : Follows U P
  attains : ∀ i, P (K i) = U i z

theorem moves_commute (shared : JointMoves U) (hp : Follows U P) (hq : Follows U Q)
    (v w : Term) : P v ∘ Q w = Q w ∘ P v := by
  apply hp _ _ v
  intro i t
  exact (hq _ (fun j s => shared j i s t) w).symm

theorem motion_shuffle {p q r s : Motion} (h : q ∘ r = r ∘ q) :
    (p ∘ q) ∘ (r ∘ s) = (p ∘ r) ∘ (q ∘ s) :=
  congrArg (fun k : Motion => p ∘ (k ∘ s)) h

theorem motion_follows {p q p' q' f : Motion}
    (hp : f ∘ p = p' ∘ f) (hq : f ∘ q = q' ∘ f) :
    f ∘ (p ∘ q) = (p' ∘ q') ∘ f := by
  change (f ∘ p) ∘ q = p' ∘ (q' ∘ f)
  rw [hp,← hq]
  rfl

theorem covers_across {p : Motion} (m : Covers (across x) p)
    (e : x ≃ₛ y) : Covers (across y) p :=
  covers_congr m (fun _ => .pair (.pair e e) (.refl _))

theorem build_idle (hu : ∀ i, Powers (U i)) : Built g K U J c (fun _ => id) where
  powers := ⟨fun _ => rfl,rfl,fun _ _ => rfl⟩
  over := by
    intro t
    have idle : Covers (across c) id := by
      intro x
      refine ⟨false, fun m => ?_⟩
      rw [Bool.xor_false]
      exact at_same ((Eqv.pair cc (.refl x)).trans (first_neutral _)).symm _
    exact covers_across idle ((change_code (act_neutral g) t).symm)
  invert := fun _ => rfl
  follows := fun _ _ _ => rfl
  attains := fun i => (hu i).idle.symm

theorem build_replace (hu : ∀ i, Powers (U i)) (h : Built g K U J x P) (e : x ≃ₛ y) :
    Built g K U J y P where
  powers := h.powers
  over := fun t => covers_across (h.over t) (change_code (change_data g e) t)
  invert := h.invert
  follows := h.follows
  attains := fun i => (h.attains i).trans ((hu i).stable e)

theorem reverse_match (hp : Powers P) (hq : Powers Q) (e : P x = Q y) :
    P (mirror x) = Q (mirror y) := by
  funext m
  apply powers_injective hp x
  change (P x ∘ P (mirror x)) m = (P x ∘ Q (mirror y)) m
  rw [powers_undo hp, e, powers_undo hq]

theorem build_flip (hu : ∀ i, Powers (U i)) (h : Built g K U J x P) :
    Built g K U J (mirror x) (fun t => P (mirror t)) where
  powers := ⟨fun e => h.powers.stable (mirror_congr e),h.powers.idle,
    fun s t => h.powers.combine (mirror s) (mirror t)⟩
  over := by
    intro t
    apply covers_across (h.over (mirror t))
    exact (must_reverse (lawful (act g x)) t).trans
      ((acted_mirror _ _).symm.trans (change_code (must_reverse (lawful g) x).symm t))
  invert := fun s => h.invert (mirror s)
  follows := fun _ eq s => h.follows _ eq (mirror s)
  attains := fun i => reverse_match h.powers (hu i) (h.attains i)

theorem build_pair (hu : ∀ i, Powers (U i)) (shared : JointMoves U)
    (hp : Built g K U J x P) (hq : Built g K U J y Q) :
    Built g K U J (x ◇ y) (fun t => P t ∘ Q t) where
  powers := by
    constructor
    · intro s t eq
      rw [hp.powers.stable eq,hq.powers.stable eq]
    · rw [hp.powers.idle,hq.powers.idle]
      rfl
    · intro s t
      rw [hp.powers.combine,hq.powers.combine]
      exact motion_shuffle (moves_commute shared hp.follows hq.follows _ _)
  over := by
    intro t
    apply covers_across (covers_comp (hp.over t) (hq.over t) (across_pair _ _))
    exact change_code (join_data g x y).symm t
  invert := fun s => motion_follows (hp.invert s) (hq.invert s)
  follows := fun f eq s =>
    (motion_follows (hp.follows f eq s).symm (hq.follows f eq s).symm).symm
  attains := by
    intro i
    rw [hp.attains, hq.attains, (hu i).combine]

theorem lift_expression (hu : ∀ i, Powers (U i)) (shared : JointMoves U)
    (initial : ∀ i, Built g K U J (K i) (U i)) (expr : Woven K z) :
    ∃ P, Built g K U J z P := by
  induction expr with
  | start => exact ⟨_,build_idle hu⟩
  | take i => exact ⟨_,initial i⟩
  | replace _ e ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,build_replace hu h e⟩
  | pair _ _ ih jh =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := jh
    exact ⟨_,build_pair hu shared h k⟩
  | flip _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,build_flip hu h⟩

/-- One witness per anchored pair and one simultaneous witness for each
anchored triple. Pair witnesses may be incompatible as functions. -/
structure Samples (D : I → Term) (r : Reader) (f : I → Reader) : Prop where
  base : Respects r
  lawfulAt : ∀ i, Respects (f i)
  home : ∀ i, turn r c = turn (f i) c
  common : ∀ i j, ∃ q : Reader, Respects q ∧
    repeated (f i) (D i) = repeated q (D i) ∧
    repeated (f j) (D j) = repeated q (D j)

def slidesBy (D : I → Term) (f : I → Reader) : I → MotionFamily :=
  fun i => repeated (f i) (D i)

variable {r : Reader} {f : I → Reader}

theorem sample_shared (data : Samples D r f) : JointMoves (slidesBy D f) := by
  intro i j v w
  obtain ⟨q,hq,hi,hj⟩ := data.common i j
  unfold slidesBy
  rw [hi,hj]
  change slide q (act (D i) v) ∘ slide q (act (D j) w) =
    slide q (act (D j) w) ∘ slide q (act (D i) v)
  rw [← slide_join hq, ← slide_join hq]
  exact slide_same hq (.swap _ _)

theorem matched_names (names : ∀ i, act g (K i) ≃ₛ D i) (i j : I) :
    act (D i) (K j) ≃ₛ act (D j) (K i) :=
  (change_code (names i).symm _).trans
    ((nesting_action _ _ _).trans ((change_data _ (interchange _ _)).trans
      ((nesting_action _ _ _).symm.trans (change_code (names j) _))))

theorem sample_initial (data : Samples D r f) (names : ∀ i, act g (K i) ≃ₛ D i) (i : I) :
    Built g K (slidesBy D f) (turn r c) (K i) (slidesBy D f i) where
  powers := repeated_powers (data.lawfulAt i) _
  over := fun s => covers_across (view_covers (data.lawfulAt i)
    (across_keeps (act (D i) s))) (change_code (names i).symm _)
  invert := by
    intro s
    rw [data.home i]
    exact repeated_reverse (data.lawfulAt i) _ _
  follows := fun _ h s => h i s
  attains := by
    intro j
    obtain ⟨q,hq,hi,hj⟩ := data.common i j
    unfold slidesBy
    rw [hi,hj]
    exact slide_same hq (matched_names names i j)

theorem home_and_generator (data : Samples D r f)
    (names : ∀ i, act g (K i) ≃ₛ D i) (span : Woven K a) :
    ∃ P, Built g K (slidesBy D f) (turn r c) a P :=
  lift_expression (fun i => repeated_powers (data.lawfulAt i) _)
    (sample_shared data) (sample_initial data names) span

theorem generator_covers (h : Built g K U (turn r c) a P) (hr : Respects r) :
    Covers (partner g) (P a ∘ turn r c) := by
  have go := h.over a
  rw [act_mark,act_mark] at go
  exact covers_comp go (view_covers hr (partner_keeps c))
    (fun v => .pair (.refl _) (home_reflection v))

theorem generator_square (h : Built g K U (turn r c) a P) (hr : Respects r) :
    (P a ∘ turn r c) ∘ (P a ∘ turn r c) = id := by
  change P a ∘ ((turn r c ∘ P a) ∘ turn r c) = id
  rw [h.invert]
  change (P a ∘ P (mirror a)) ∘ (turn r c ∘ turn r c) = id
  rw [powers_undo h.powers, turn_twice hr]
  rfl

theorem odd_move (e : z ≃ₛ x ◇ x ◇ a) : z ◇ mirror x ≃ₛ x ◇ a :=
  ((Eqv.pair e (.refl _)).trans (.assoc _ _ _)).trans ((shuffle x x a (mirror x)).trans
    ((Eqv.pair (.refl _) (opposite _)).trans (neutral _)))

theorem odd_conjugacy (h : Built g K U J a P) (i : I) (e : K i ≃ₛ x ◇ x ◇ a) :
    P x ∘ (P a ∘ J) = (P (K i) ∘ J) ∘ P x := by
  change (P x ∘ P a) ∘ J = P (K i) ∘ (J ∘ P x)
  rw [h.invert]
  change (P x ∘ P a) ∘ J = (P (K i) ∘ P (mirror x)) ∘ J
  rw [← h.powers.combine,← h.powers.combine,h.powers.stable (odd_move e)]

theorem odd_destination (names : ∀ i, act g (K i) ≃ₛ D i) (i : I)
    (e : K i ≃ₛ x ◇ x ◇ a) : across (act g x) g ≃ₛ D i := by
  have b : g ≃ₛ act g a := by rw [act_mark]; exact .refl _
  exact (Eqv.pair (join_data g x x).symm b).trans ((join_data _ _ _).symm.trans
    ((change_data g e.symm).trans (names i)))

theorem initial_turn (data : Samples D r f)
    (h : Built g K (slidesBy D f) (turn r c) a P) (i : I) :
    P (K i) ∘ turn r c = turn (f i) (D i) := by
  rw [h.attains i, data.home i, slidesBy, repeat_single, slide_turn (data.lawfulAt i)]

/-- An odd local code provides an actual fixed loop for the synthesized
generator. The conjugating operation need not fix the mark itself. -/
theorem generator_fixed (data : Samples D r f)
    (h : Built g K (slidesBy D f) (turn r c) a P)
    (names : ∀ i, act g (K i) ≃ₛ D i) (span : Woven K a) :
    (P a ∘ turn r c) (atMark g false) = atMark g false := by
  obtain ⟨i,t,e⟩ := odd_name span
  have join := odd_conjugacy h i e
  rw [initial_turn data h i] at join
  have go := h.over t
  rw [act_mark] at go
  obtain ⟨b,byStep⟩ := go g
  apply powers_injective h.powers t
  change (P t ∘ (P a ∘ turn r c)) (atMark g false) = _
  rw [join,Function.comp_apply,byStep,at_same (odd_destination names i e),
    turn_start (data.lawfulAt i)]

theorem recover_powers (h : Built g K U (turn r c) a P)
    {q : Reader} (hq : Respects q) (same : turn q c = turn r c)
    (here : turn q g = P a ∘ turn r c) : P = repeated q g := by
  apply powers_from_a h.powers (repeated_powers hq g)
  rw [repeat_single]
  have eq : P a ∘ turn q c = slide q g ∘ turn q c := by
    rw [slide_turn hq,here,same]
  funext v
  have out := congrFun eq (turn q c v)
  change P a ((turn q c ∘ turn q c) v) = slide q g ((turn q c ∘ turn q c) v) at out
  rw [turn_twice hq] at out
  exact out

theorem sample_glue (data : Samples D r f) (someRow : ∃ i, ¬ D i ≃ₛ c) :
    ∃ q : Reader, Respects q ∧ turn q c = turn r c ∧ ∀ i, turn q (D i) = turn (f i) (D i) := by
  obtain ⟨w,ne,L,names,span⟩ := primitive_codes someRow
  obtain ⟨P,h⟩ := home_and_generator data names span
  obtain ⟨q,hq,same,here⟩ := two_turns data.base ne
    (generator_covers h data.base) (generator_square h data.base)
    (generator_fixed data h names span)
  refine ⟨q,hq,same,fun i => ?_⟩
  rw [← initial_turn data h i, recover_powers h hq same here, ← same, repeated,
      slide_same hq (names i), slide_turn hq]

end Splitting.Gluing
