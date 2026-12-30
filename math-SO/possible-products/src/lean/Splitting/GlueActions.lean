import Splitting.GlueBasis
import Splitting.Ladder

namespace Splitting.Gluing
open Splitting Splitting.Term Splitting.Marks Splitting.Panels

abbrev Marked := Form × Bool
abbrev Motion := Marked → Marked
abbrev MotionFamily := Term → Motion

def atMark (x : Term) (m : Bool) : Marked := (normal x, m)
def Keeps (f : Term → Term) : Prop := ∀ {x y}, x ≃ₛ y → f x ≃ₛ f y
def Covers (f : Term → Term) (p : Motion) : Prop :=
  ∀ x, ∃ t : Bool, ∀ m, p (atMark x m) = atMark (f x) (xor m t)
def viewBy (q : Reader) (f : Term → Term) : Motion := fun h =>
  let x := showForm h.1
  atMark (f x) (xor h.2 (xor (q x) (q (f x))))
def across (d x : Term) := (d ◇ d) ◇ x
def turn (q : Reader) (u : Term) := viewBy q (partner u)
def slide (q : Reader) (d : Term) := viewBy q (across d)
def repeated (q : Reader) (d : Term) : MotionFamily := fun t => slide q (act d t)

variable {x y d e u g : Term} {q r : Reader} {f h k : Term → Term} {p s : Motion}

/-- Extensionality on a normal spelling, allowing the proof to use any input. -/
theorem at_ext (same : ∀ x m, p (atMark x m) = s (atMark x m)) : p = s := by
  funext z
  obtain ⟨v,m⟩ := z
  have a₁ := same (showForm v) m
  rw [atMark, normal_show] at a₁
  exact a₁

theorem at_same (e : x ≃ₛ y) (m : Bool) : atMark x m = atMark y m := by
  rw [atMark,atMark,(normal_iff _ _).mp e]

theorem view_apply (hq : Respects q) (ok : Keeps f) (x : Term) (m : Bool) :
    viewBy q f (atMark x m) = atMark (f x) (xor m (xor (q x) (q (f x)))) := by
  change atMark (f (showForm (normal x)))
      (xor m (xor (q (showForm (normal x))) (q (f (showForm (normal x)))))) = _
  rw [hq _ _ (reduces x).symm, hq _ _ (ok (reduces x).symm), at_same (ok (reduces x).symm)]

theorem view_covers (hq : Respects q) (ok : Keeps f) : Covers f (viewBy q f) :=
  fun x => ⟨_, view_apply hq ok x⟩

theorem covers_congr (hp : Covers f p) (eq : ∀ t, f t ≃ₛ h t) : Covers h p := by
  intro t
  obtain ⟨b,hb⟩ := hp t
  exact ⟨b,fun m => (hb m).trans (at_same (eq t) _)⟩

theorem covers_comp (hp : Covers f p) (hs : Covers h s)
    (eq : ∀ t, f (h t) ≃ₛ k t) : Covers k (p ∘ s) := by
  intro t
  obtain ⟨v,ev⟩ := hs t
  obtain ⟨w,ew⟩ := hp (h t)
  refine ⟨xor v w, fun m => ?_⟩
  rw [Function.comp_apply,ev,ew,Bool.xor_assoc,at_same (eq t)]

theorem view_same (hq : Respects q) (eq : ∀ t, f t ≃ₛ h t) :
    viewBy q f = viewBy q h := by
  funext z
  dsimp only [viewBy]
  rw [hq _ _ (eq _),at_same (eq _)]

theorem view_chain (hq : Respects q) (hf : Keeps f) (hh : Keeps h) (hk : Keeps k)
    (eq : ∀ x, f (h x) ≃ₛ k x) :
    viewBy q f ∘ viewBy q h = viewBy q k := by
  apply at_ext
  intro x m
  rw [Function.comp_apply,view_apply hq hh,view_apply hq hf,view_apply hq hk,
    hq _ _ (eq x),at_same (eq x)]
  simp only [Bool.xor_assoc, ← Bool.xor_assoc (q (h x)) (q (h x)), Bool.xor_self, Bool.false_xor]

theorem view_idle (hq : Respects q) : viewBy q id = id := by
  apply at_ext
  intro x m
  rw [view_apply (f := id) hq (fun e => e),id_eq,id_eq,Bool.xor_self,Bool.xor_false]

theorem across_keeps (d : Term) : Keeps (across d) :=
  fun t => .pair (.refl _) t

theorem partner_keeps (u : Term) : Keeps (partner u) :=
  fun t => .pair (.refl _) (mirror_congr t)

theorem slide_same (hq : Respects q) (eq : d ≃ₛ e) : slide q d = slide q e :=
  view_same hq (fun _ => .pair (.pair eq eq) (.refl _))

theorem slide_idle (hq : Respects q) : slide q c = id :=
  (view_same (f := across c) (h := id) hq
    (fun t => (Eqv.pair cc (.refl t)).trans (first_neutral _))).trans (view_idle hq)

theorem across_pair (d e x : Term) : across d (across e x) ≃ₛ across (d ◇ e) x :=
  (Eqv.assoc _ _ _).symm.trans (.pair (shuffle _ _ _ _) (.refl _))

theorem slide_join (hq : Respects q) (d e : Term) :
    slide q (d ◇ e) = slide q d ∘ slide q e :=
  (view_chain hq (across_keeps d) (across_keeps e) (across_keeps _) (across_pair _ _)).symm

theorem turn_twice (hq : Respects q) (u : Term) : turn q u ∘ turn q u = id :=
  (view_chain hq (partner_keeps u) (partner_keeps u) (k := id) (fun e => e)
    (partner_involution _)).trans (view_idle hq)

theorem home_reflection (x : Term) : partner c x ≃ₛ mirror x :=
  (Eqv.pair cc (.refl _)).trans (first_neutral _)

theorem slide_turn (hq : Respects q) (d : Term) :
    slide q d ∘ turn q c = turn q d :=
  view_chain hq (across_keeps d) (partner_keeps c) (partner_keeps d)
    (fun x => .pair (.refl _) (home_reflection x))

theorem turn_slide (hq : Respects q) (d : Term) :
    turn q c ∘ slide q d = turn q (mirror d) :=
  view_chain hq (partner_keeps c) (across_keeps d) (partner_keeps (mirror d))
    (fun x => home_reflection (across d x))

theorem turn_start (hq : Respects q) (u : Term) (m : Bool) :
    turn q u (atMark u m) = atMark u m := by
  have eq : partner u u ≃ₛ u := undo_common _ _
  rw [turn,view_apply hq (partner_keeps u),hq _ _ eq,at_same eq,Bool.xor_self,Bool.xor_false]

theorem reflected_input (u x : Term) : partner u (x ◇ u) ≃ₛ mirror x ◇ u :=
  (partner_input u (x ◇ u)).symm.trans (.pair (mirror_congr (undo_common x u)) (.refl u))

theorem turn_input (hq : Respects q) (u x : Term) (m : Bool) :
    turn q u (atMark (x ◇ u) m) = atMark (mirror x ◇ u) (xor m (bit q u x)) := by
  rw [turn, view_apply hq (partner_keeps u), hq _ _ (reflected_input u x),
    at_same (reflected_input u x)]
  rfl

theorem center_ext (u : Term)
    (same : ∀ x m, p (atMark (x ◇ u) m) = s (atMark (x ◇ u) m)) : p = s := by
  apply at_ext
  intro x m
  have eq := same (gap x u) m
  rw [at_same (show gap x u ◇ u ≃ₛ x from place x u)] at eq
  exact eq

theorem turn_unique (hq : Respects q) (hr : Respects r)
    (same : ∀ x, bit q u x = bit r u x) : turn q u = turn r u := by
  apply center_ext u
  intro x m
  rw [turn_input hq,turn_input hr,same x]

/-- The charge obtained by following a marked operation from the first
endpoint of the comparison. -/
def localBit (u : Term) (p : Motion) : Reader := fun x =>
  (p (atMark (x ◇ u) false)).2

theorem bit_from_turn (hq : Respects q) (u x : Term) :
    localBit u (turn q u) x = bit q u x := by
  rw [localBit, turn_input hq,Bool.false_xor]
  rfl

theorem turn_agreement (hq : Respects q) (hr : Respects r)
    (e : turn q u = turn r u) (x : Term) : bit q u x = bit r u x := by
  rw [← bit_from_turn hq,← bit_from_turn hr,e]

theorem local_apply (over : Covers (partner u) p) (x : Term) (m : Bool) :
    p (atMark (x ◇ u) m) = atMark (mirror x ◇ u) (xor m (localBit u p x)) := by
  obtain ⟨t,h⟩ := over (x ◇ u)
  rw [localBit,h,h,Bool.false_xor,at_same (reflected_input u x)]
  rfl

theorem local_reverse (over : Covers (partner u) p) (sq : p ∘ p = id) (x : Term) :
    localBit u p x = localBit u p (mirror x) := by
  have eq := congrFun sq (atMark (x ◇ u) false)
  rw [Function.comp_apply,id_eq,local_apply over,local_apply over,
    Bool.false_xor,reverse_twice] at eq
  have bits : xor (localBit u p x) (localBit u p (mirror x)) = false :=
    congrArg Prod.snd eq
  revert bits
  cases localBit u p x <;> cases localBit u p (mirror x) <;> decide

theorem local_congr (p : Motion) (e : x ≃ₛ y) (u : Term) :
    localBit u p x = localBit u p y := by
  rw [localBit,localBit,at_same (Eqv.pair e (.refl u))]

theorem local_valid (over : Covers (partner u) p) (sq : p ∘ p = id)
    (fixedPoint : p (atMark u false) = atMark u false) : ValidRow (localBit u p) := by
  constructor
  · rintro x y (h|h)
    · exact local_congr p h u
    · exact (local_congr p h u).trans (local_reverse over sq y).symm
  · intro x h
    rw [localBit,at_same ((Eqv.pair h (.refl u)).trans (first_neutral u)),fixedPoint]
    rfl

theorem local_turn (over : Covers (partner u) p) (hq : Respects q)
    (agree : ∀ x, bit q u x = localBit u p x) : turn q u = p := by
  apply center_ext u
  intro x m
  rw [turn_input hq,local_apply over,agree x]

/-- the two-row construction applied to an anchor and a synthesized row. -/
theorem two_turns (hq : Respects q) (ne : ¬ g ≃ₛ c)
    (over : Covers (partner g) p) (sq : p ∘ p = id)
    (fixedPoint : p (atMark g false) = atMark g false) :
    ∃ r : Reader, Respects r ∧ turn r c = turn q c ∧ turn r g = p := by
  have valid : ValidRow (bit q c) :=
    ⟨fun _ _ e => bit_same hq (.refl _) e, fun _ e => bit_trivial hq e⟩
  let U : Lane := ⟨c,bit q c,valid⟩
  let V : Lane := ⟨g,localBit g p,local_valid over sq fixedPoint⟩
  obtain ⟨f,hf,w,k⟩ := realize_lanes (U := U) (V := V) (fun e => ne e.symm)
  exact ⟨f,hf,turn_unique hf hq w,local_turn over hf k⟩

/-- An instruction acts by composition of marked operations. -/
structure Powers (P : MotionFamily) : Prop where
  stable : ∀ {x y : Term}, x ≃ₛ y → P x = P y
  idle : P c = id
  combine : ∀ x y, P (x ◇ y) = P x ∘ P y

variable {P Q : MotionFamily}

theorem powers_undo (h : Powers P) (x : Term) : P x ∘ P (mirror x) = id :=
  (h.combine x (mirror x)).symm.trans ((h.stable (opposite x)).trans h.idle)

theorem powers_restore (h : Powers P) (x : Term) : P (mirror x) ∘ P x = id :=
  (h.combine (mirror x) x).symm.trans
    ((h.stable ((Eqv.swap _ _).trans (opposite x))).trans h.idle)

theorem powers_injective (h : Powers P) (x : Term) {y z : Marked} (eq : P x y = P x z) :
    y = z := by
  have b := congrArg (P (mirror x)) eq
  change (P (mirror x) ∘ P x) y = (P (mirror x) ∘ P x) z at b
  rw [powers_restore h] at b
  exact b

theorem powers_swap (h : Powers P) (x y : Term) : P x ∘ P y = P y ∘ P x :=
  (h.combine _ _).symm.trans ((h.stable (.swap _ _)).trans (h.combine _ _))

theorem powers_from_a (h : Powers P) (k : Powers Q) (e : P a = Q a) : P = Q := by
  funext x
  induction x with
  | a => exact e
  | c => exact h.idle.trans k.idle.symm
  | b =>
    funext z
    apply powers_injective h a
    change (P a ∘ P (mirror a)) z = (P a ∘ Q (mirror a)) z
    rw [powers_undo h, e, powers_undo k]
  | join x y ih jh => rw [h.combine,k.combine,ih,jh]

theorem repeated_powers (hq : Respects q) (d : Term) : Powers (repeated q d) where
  stable := fun e => slide_same hq (change_data d e)
  idle := (slide_same hq (act_neutral d)).trans (slide_idle hq)
  combine := fun x y => (slide_same hq (join_data d x y)).trans (slide_join hq _ _)

theorem repeat_single (q : Reader) (d : Term) : repeated q d a = slide q d := by
  rw [repeated,act_mark]

theorem repeated_same (hq : Respects q) (hr : Respects r)
    (home : turn q c = turn r c) (here : turn q d = turn r d) :
    repeated q d = repeated r d := by
  apply powers_from_a (repeated_powers hq _) (repeated_powers hr _)
  rw [repeat_single,repeat_single]
  have eq : slide q d ∘ turn q c = slide r d ∘ turn q c := by
    rw [slide_turn hq,here,home,slide_turn hr]
  funext z
  have out := congrFun eq (turn q c z)
  change slide q d ((turn q c ∘ turn q c) z) = slide r d ((turn q c ∘ turn q c) z) at out
  rw [turn_twice hq] at out
  exact out

theorem repeated_reverse (hq : Respects q) (d x : Term) :
    turn q c ∘ repeated q d x = repeated q d (mirror x) ∘ turn q c := by
  rw [repeated,repeated,turn_slide hq,slide_same hq (must_reverse (lawful d) x),slide_turn hq]

end Splitting.Gluing
