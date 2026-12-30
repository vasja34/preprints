import Splitting.Walk

namespace Splitting.Panels
open Splitting Splitting.Term Splitting.Marks

variable {p q r t u v w : Term} {e : Entry} {K : Kept} {F : Answers}
variable {L M N : List Entry} {n i j k l : Nat}

/-- Write copies of the pair AA. Zero copies use the derived neutral object. -/
def strip : Nat → Term
  | 0 => c
  | n + 1 => strip n ◇ two

def doubledStrip (i : Nat) : Term := strip i ◇ strip i

theorem strip_one : strip 1 ≃ₛ two := first_neutral _

theorem strip_run (i : Nat) :
    strip (i+1) ≃ₛ act two (showForm (.pos (visit i))) := by
  induction i with
  | zero => exact strip_one
  | succ i ih =>
    exact (Eqv.pair ih (.refl two)).trans
      (join_data two (showForm (.pos (visit i))) a).symm

theorem strip_pos (i : Nat) : ¬ strip (i+1) ≃ₛ c := by
  intro h
  have eq := ((no_zero _ _).mp ((strip_run i).symm.trans h)).resolve_left
    (show ¬ two ≃ₛ c by rw [normal_iff]; decide)
  rw [normal_iff, normal_show] at eq
  cases eq

theorem strip_injective (h : strip i ≃ₛ strip j) : i = j := by
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact False.elim (strip_pos j h.symm)
  | succ i =>
    cases j with
    | zero => exact False.elim (strip_pos i h)
    | succ j =>
      have hh := (strip_run i).symm.trans (h.trans (strip_run j))
      have k := (faithful two (by rw [normal_iff]; decide) _ _).mp hh
      rw [normal_iff, normal_show, normal_show] at k
      exact congrArg Nat.succ (visit_injective (Form.pos.inj k))

theorem strip_add (i j : Nat) : strip (i+j) ≃ₛ strip i ◇ strip j := by
  induction j with
  | zero => exact (neutral _).symm
  | succ j ih => exact (Eqv.pair ih (.refl _)).trans (.assoc _ _ _)

theorem block_add (i j : Nat) :
    doubledStrip (i+j) ≃ₛ doubledStrip i ◇ doubledStrip j :=
  (Eqv.pair (strip_add i j) (strip_add i j)).trans (shuffle _ _ _ _)

theorem block_injective (h : doubledStrip i ≃ₛ doubledStrip j) : i = j :=
  strip_injective ((double_cancel _ _).mp h)

theorem strip_off (i : Nat) : toggle (strip i) = false := by
  induction i with
  | zero => rfl
  | succ _ ih => rw [strip, toggle, ih]; rfl

theorem split_run (x : Term) (s : Run) :
    ∃ y, runOf x s ≃ₛ y ◇ y ∨ runOf x s ≃ₛ y ◇ y ◇ x := by
  induction s with
  | tip => exact ⟨c, .inr ((Eqv.pair cc (.refl _)).trans (first_neutral _)).symm⟩
  | more s ih =>
    obtain ⟨y, h|h⟩ := ih
    · exact ⟨y, .inr (.pair h (.refl _))⟩
    · exact ⟨y ◇ x, .inl ((Eqv.pair h (.refl x)).trans
        ((Eqv.assoc _ _ _).trans (shuffle _ _ _ _)))⟩

theorem toggle_double (h : p ≃ₛ q ◇ q) : toggle p = false :=
  (toggle_object _ _ h).trans (Bool.xor_self _)

theorem even_run (x : Term) (s : Run) (hx : toggle x = true)
    (hs : toggle (runOf x s) = false) : ∃ y, runOf x s ≃ₛ y ◇ y := by
  obtain ⟨y, h|h⟩ := split_run x s
  · exact ⟨y, h⟩
  · have bad := (toggle_object _ _ h).symm.trans hs
    rw [toggle, toggle, Bool.xor_self, hx] at bad
    cases bad

theorem toggle_off_iff (p : Term) : toggle p = false ↔ ∃ x, p ≃ₛ x ◇ x := by
  refine ⟨fun hp => ?_, fun ⟨_, h⟩ => toggle_double h⟩
  have h := reduces p
  have off := (toggle_object _ _ h).symm.trans hp
  suffices ∃ x, showForm (normal p) ≃ₛ x ◇ x from
    let ⟨x, k⟩ := this
    ⟨x, h.trans k⟩
  cases hn : normal p with
  | mid => exact ⟨c, cc.symm⟩
  | pos i => rw [hn] at off; exact even_run a i rfl off
  | neg i => rw [hn] at off; exact even_run b i rfl off

/-- Complete rows. Equivalent spellings of a setting or input are permitted.
    Trivial comparisons are omitted. -/
def ThreeRows (n : Nat) : Kept := fun j =>
  (j.1 ≃ₛ c ∨ j.1 ≃ₛ strip 1 ∨ j.1 ≃ₛ strip n) ∧ ¬ j.2 ≃ₛ c

/-- The prescription is an array of proposed comparisons, not a detector. -/
def longOnly (n : Nat) : Answers := fun j =>
  decide (normal j.1 = normal (strip n)) && toggle (firstEnd j)

theorem toggle_pair (h : p ◇ q ≃ₛ u ◇ u) : toggle p = toggle q := by
  have t := toggle_double h
  rw [toggle] at t
  revert t
  cases toggle p <;> cases toggle q <;> decide

theorem end_sum (j : Entry) : firstEnd j ◇ lastEnd j ≃ₛ j.1 ◇ j.1 :=
  (shuffle _ _ _ _).trans ((Eqv.pair (opposite _) (.refl _)).trans (first_neutral _))

theorem longOnly_same (n : Nat) (h : SameEntry u p v q) :
    longOnly n (u,p) = longOnly n (v,q) := by
  have k := (entry_iff _ _ _ _).mp h
  have z : toggle (firstEnd (u,p)) = toggle (firstEnd (v,q)) := by
    rcases h with h|h
    · exact toggle_object _ _ h.1
    · exact (toggle_object _ _ h.1).trans (toggle_pair (end_sum (v,q))).symm
  simp only [longOnly, (normal_iff u v).mp k.1, z]

theorem longOnly_spec (n : Nat) (j : Entry) :
    longOnly n j = true ↔ j.1 ≃ₛ strip n ∧ ¬ ∃ x, firstEnd j ≃ₛ x ◇ x := by
  rw [longOnly, Bool.and_eq_true, decide_eq_true_eq, normal_iff,
    ← toggle_off_iff]
  cases toggle (firstEnd j) <;> simp

theorem settings_distinct (h : 2 ≤ n) :
    Distinct [c, strip 1, strip n] := by
  have ns : ¬ strip 1 ≃ₛ strip n := fun eq => by have := strip_injective eq; omega
  have nc : ¬ c ≃ₛ strip n := fun eq => by
    have := strip_injective (i := 0) eq
    omega
  simp [Distinct, ns, nc, show ¬ c ≃ₛ strip 1 from fun e => strip_pos 0 e.symm]

/- Read the comparison rule walks a step at a time. A step may use either orientation
   and permits arbitrary changes of representatives at both ends. -/
def Crossing (e : Entry) (p q : Term) : Prop :=
  (p ≃ₛ firstEnd e ∧ q ≃ₛ lastEnd e) ∨ (p ≃ₛ lastEnd e ∧ q ≃ₛ firstEnd e)

inductive Journey (K : Kept) : Term → Term → List Entry → Prop where
  | rest {p q : Term} : p ≃ₛ q → Journey K p q []
  | step {p q r : Term} {e : Entry} {L : List Entry} :
      K e → Crossing e p q → Journey K q r L → Journey K p r (e :: L)

theorem crossing_symm (h : Crossing e p q) : Crossing e q p :=
  h.symm.imp And.symm And.symm

theorem crossing_first (h : Crossing e p q) (k : r ≃ₛ p) : Crossing e r q :=
  h.imp (fun a => ⟨k.trans a.1, a.2⟩) (fun a => ⟨k.trans a.1, a.2⟩)

theorem crossing_sum (h : Crossing e p q) : p ◇ q ≃ₛ e.1 ◇ e.1 := by
  rcases h with h|h
  · exact (Eqv.pair h.1 h.2).trans (end_sum _)
  · exact (Eqv.pair h.1 h.2).trans ((Eqv.swap _ _).trans (end_sum _))

theorem journey_start (h : Journey K p q L) (k : r ≃ₛ p) : Journey K r q L := by
  cases h with
  | rest t => exact .rest (k.trans t)
  | step ok e tail => exact .step ok (crossing_first e k) tail

theorem journey_join (h : Journey K p q L) (d : Journey K q r M) :
    Journey K p r (L ++ M) := by
  induction h with
  | rest t => exact journey_start d t
  | step ok e _ ih => exact .step ok e (ih d)

theorem journey_back (h : Journey K p q L) : Journey K q p L.reverse := by
  induction h with
  | rest t => exact .rest t.symm
  | step ok e _ ih =>
    rw [List.reverse_cons]
    exact journey_join ih (.step ok (crossing_symm e) (.rest (.refl _)))

theorem journey_end (h : Journey K p q L) (k : q ≃ₛ r) : Journey K p r L := by
  simpa only [List.reverse_reverse] using journey_back (journey_start (journey_back h) k.symm)

theorem journey_of_walk (h : Walk K p q L) : Journey K p q L := by
  induction h with
  | free k => exact .rest k
  | cross ok => exact .step ok (.inl ⟨.refl _,.refl _⟩) (.rest (.refl _))
  | back _ ih => exact journey_back ih
  | join _ _ ih jh => exact journey_join ih jh

theorem journey_split (h : Journey K p q (L ++ M)) :
    ∃ r, Journey K p r L ∧ Journey K r q M := by
  induction L generalizing p with
  | nil => exact ⟨_, .rest (.refl _), h⟩
  | cons e L ih =>
    cases h with
    | step ok a t =>
      obtain ⟨_, fst, snd⟩ := ih t
      exact ⟨_, .step ok a fst, snd⟩

theorem journey_subset (h : Journey K p q L) : ∀ j ∈ L, K j := by
  induction h with
  | rest _ => simp
  | step ok _ _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ok
    · exact ih _ hj

/- A bounded list can be traversed arbitrarily often. Split repeated
   occurrences before using a bound on the number of entries. -/
theorem repeated_entry (h : ¬ L.Nodup) :
    ∃ P e M N, L = P ++ e :: (M ++ e :: N) := by
  induction L with
  | nil => exact False.elim (h List.nodup_nil)
  | cons a L ih =>
    by_cases ha : a ∈ L
    · obtain ⟨M,N,eq⟩ := List.append_of_mem ha
      exact ⟨[],a,M,N,by rw [eq]; rfl⟩
    · obtain ⟨P,e,M,N,eq⟩ := ih (fun good => h (List.nodup_cons.mpr ⟨ha,good⟩))
      exact ⟨a::P,e,M,N,by rw [eq]; rfl⟩

theorem match_crossings (h : Crossing e p q) (j : Crossing e r t) :
    (p ≃ₛ r ∧ q ≃ₛ t) ∨ (p ≃ₛ t ∧ q ≃ₛ r) := by
  rcases h with h|h <;> rcases j with j|j
  · exact .inl ⟨h.1.trans j.1.symm,h.2.trans j.2.symm⟩
  · exact .inr ⟨h.1.trans j.2.symm,h.2.trans j.1.symm⟩
  · exact .inr ⟨h.1.trans j.2.symm,h.2.trans j.1.symm⟩
  · exact .inl ⟨h.1.trans j.1.symm,h.2.trans j.2.symm⟩

theorem closed_nodup (small : ∀ x J, Journey K x x J → J.Nodup → switches F J = false)
    (h : Journey K p p L) : switches F L = false := by
  suffices ∀ k : Nat, ∀ x J, J.length ≤ k → Journey K x x J → switches F J = false from
    this _ p L (Nat.le_refl _) h
  intro k
  induction k with
  | zero =>
    intro x J hj _
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hj)
    rw [eq]
    rfl
  | succ k ih =>
    intro x J hj walk
    by_cases simple : J.Nodup
    · exact small x J walk simple
    obtain ⟨P,e,M,N,rfl⟩ := repeated_entry simple
    obtain ⟨q, front, rest⟩ := journey_split walk
    cases rest with
    | step ok f tail =>
      obtain ⟨t, middle, rest⟩ := journey_split tail
      cases rest with
      | step ok' g back =>
        have outer := journey_join back front
        simp only [List.length_append,List.length_cons] at hj
        rw [switches_join, switches, switches_join, switches]
        rcases match_crossings f g with ⟨one,two⟩|⟨one,two⟩
        · have first := ih _ (e::M) (by simp; omega)
            (.step ok f (journey_end middle one.symm))
          have second := ih _ (e::(N++P)) (by simp; omega)
            (.step ok' g (journey_end outer one))
          rw [switches] at first
          rw [switches, switches_join] at second
          revert first second
          cases F e <;> cases switches F P <;> cases switches F M <;>
            cases switches F N <;> decide
        · have first := ih _ M (by omega) (journey_end middle two.symm)
          have second := ih _ (N++P) (by simp; omega) (journey_end outer one)
          rw [switches_join] at second
          rw [first]
          revert second
          cases F e <;> cases switches F P <;> cases switches F N <;> decide

/- A path splits its row uses into two alternating lists. The counts i,j
   record use of the middle row and r,s record use of the long row.
   Each list describes a written block, without evaluating the starting term. -/
def blink : Nat → Bool
  | 0 => false
  | k + 1 => !(blink k)

theorem crossing_mark (h : Crossing e p q) :
    toggle (firstEnd e) = toggle p := by
  have eq := toggle_pair (crossing_sum h)
  rcases h with h|h
  · exact (toggle_object _ _ h.1).symm
  · exact (toggle_object _ _ h.2).symm.trans eq.symm

theorem crossing_strip (h : Crossing e p q) (s : e.1 ≃ₛ strip k) :
    doubledStrip k ≃ₛ p ◇ q :=
  ((crossing_sum h).trans (Eqv.pair s s)).symm

theorem count_step (hn : 2 ≤ n) (ok : ThreeRows n e) (h : Crossing e p q)
    (i k : Nat) :
    ∃ j t : Nat, j ≤ i+1 ∧
      doubledStrip (j+n*t) ≃ₛ (p ◇ q) ◇ doubledStrip (i+n*k) ∧
      ∀ l, xor (longOnly n e) (toggle q && xor (blink k) (blink l)) =
        (toggle p && xor (blink l) (blink t)) := by
  have ht := toggle_pair (crossing_sum h)
  have dark (m : Nat) (hm : m < n) (eq : e.1 ≃ₛ strip m) : longOnly n e = false := by
    apply (Bool.not_eq_true _).mp
    intro yes
    have bad := (longOnly_spec _ _).mp yes
    exact (Nat.ne_of_lt hm) (strip_injective (eq.symm.trans bad.1))
  rcases ok.1 with z|one|far
  · refine ⟨i,k,Nat.le_succ _,?_,?_⟩
    · have step := (crossing_sum h).trans ((Eqv.pair z z).trans cc)
      exact ((Eqv.pair step (.refl _)).trans (first_neutral _)).symm
    · intro l
      rw [dark 0 (by omega) z, ← ht, Bool.false_xor, Bool.xor_comm]
  · refine ⟨i+1,k,Nat.le_refl _,?_,?_⟩
    · rw [show i+1+n*k = 1+(i+n*k) by omega]
      exact (block_add _ _).trans (.pair (crossing_strip h one) (.refl _))
    · intro l
      rw [dark 1 (by omega) one, ← ht, Bool.false_xor, Bool.xor_comm]
  · refine ⟨i,k+1,Nat.le_succ _,?_,?_⟩
    · rw [show i+n*(k+1) = n+(i+n*k) by rw [Nat.mul_succ]; omega]
      exact (block_add _ _).trans (.pair (crossing_strip h far) (.refl _))
    · intro l
      rw [longOnly, (normal_iff _ _).mp far, crossing_mark h, ← ht, blink]
      simp only [decide_true, Bool.true_and]
      cases toggle p <;> cases blink l <;> cases blink k <;> decide

def Balanced (n : Nat) (p q : Term) (L : List Entry) : Prop :=
  ∃ i j r s k : Nat,
    switches (longOnly n) L = (toggle p && xor (blink r) (blink s)) ∧
    ((L.length = k+k ∧ i ≤ k ∧ j ≤ k ∧
      p ◇ doubledStrip (i+n*r) ≃ₛ q ◇ doubledStrip (j+n*s)) ∨
     (L.length = k+k+1 ∧ i ≤ k ∧ j ≤ k+1 ∧
      (p ◇ q) ◇ doubledStrip (i+n*r) ≃ₛ doubledStrip (j+n*s)))

theorem alternating_balance (hn : 2 ≤ n) (h : Journey (ThreeRows n) p q L) :
    Balanced n p q L := by
  induction h with
  | rest eq =>
    refine ⟨0,0,0,0,0,?_,.inl ⟨rfl,Nat.le_refl _,Nat.le_refl _,.pair eq (.refl _)⟩⟩
    simp [switches, blink]
  | @step p t q e L ok h tail ih =>
    obtain ⟨i,j,r,s,k,marks,legs⟩ := ih
    obtain ⟨i',r',bound,step,flips⟩ := count_step hn ok h i r
    have mark : switches (longOnly n) (e::L) =
        (toggle p && xor (blink s) (blink r')) := by
      rw [switches, marks, flips]
    rcases legs with ⟨len,bi,bj,leg⟩|⟨len,bi,bj,leg⟩
    · refine ⟨j,i',s,r',k,mark,.inr ⟨by simp [len],bj,by omega,?_⟩⟩
      exact (Eqv.assoc _ _ _).trans ((Eqv.pair (.refl _) leg.symm).trans
        ((Eqv.assoc _ _ _).symm.trans step.symm))
    · refine ⟨j,i',s,r',k+1,mark,.inl ⟨by simp [len]; omega,bj,by omega,?_⟩⟩

      exact (Eqv.pair (.refl _) leg.symm).trans
        ((Eqv.assoc _ _ _).symm.trans
        ((Eqv.pair (Eqv.assoc _ _ _).symm (.refl _)).trans
        ((Eqv.pair (.swap _ _) (.refl _)).trans
        ((Eqv.assoc _ _ _).trans (.pair (.refl _) step.symm)))))

theorem alternating_counts (hi : i < n) (hj : j < n) (eq : i+n*k = j+n*l) : k = l := by
  have le (s t : Nat) (h : s < t) : n*s+n ≤ n*t := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left n h
  rcases Nat.lt_trichotomy k l with h|h|h
  · have := le k l h
    omega
  · exact h
  · have := le l k h
    omega

theorem odd_return_off (h : (p ◇ p) ◇ doubledStrip i ≃ₛ doubledStrip j) :
    toggle p = false := by
  have eq : p ◇ strip i ≃ₛ strip j := (double_cancel _ _).mp
    ((shuffle p p (strip i) (strip i)).symm.trans h)
  have tag := toggle_object _ _ eq
  simpa only [toggle,strip_off,Bool.xor_false] using tag

theorem short_return (hn : 2 ≤ n) (h : Journey (ThreeRows n) p p L)
    (short : L.length < 2*n) : switches (longOnly n) L = false := by
  obtain ⟨i,j,r,s,k,marks,legs⟩ := alternating_balance hn h
  rw [marks]
  rcases legs with ⟨len,bi,bj,leg⟩|⟨_,_,_,leg⟩
  · have eq := cancel ((Eqv.swap _ _).trans (leg.trans (.swap _ _)))
    have counts := alternating_counts (i := i) (j := j) (n := n)
      (by omega) (by omega) (block_injective eq)
    rw [counts, Bool.xor_self, Bool.and_false]
  · rw [odd_return_off leg,Bool.false_and]

theorem journey_enlarge {K' : Kept} (sub : ∀ j, K j → K' j)
    (h : Journey K p q L) : Journey K' p q L := by
  induction h with
  | rest eq => exact .rest eq
  | step ok cr _ ih => exact .step (sub _ ok) cr ih

/-- Any fewer than 2n prescribed entries have one common reader.
    Repetitions in a test panel do not invalidate the bound. -/
theorem all_short_fit (hn : 2 ≤ n) (J : List Entry)
    (chosen : ∀ j ∈ J, ThreeRows n j) (short : J.length < 2*n) :
    Realized (fun j => j ∈ J) (longOnly n) := by
  apply (realization_iff _ _).mpr
  intro t L walk
  refine closed_nodup ?_ (journey_of_walk walk)
  intro x P path simple
  have le : P.length ≤ J.length := simple.length_le_of_subset (journey_subset path)
  exact short_return hn (journey_enlarge chosen path) (by omega)

/- A return with exactly one marked step. Every individual comparison below
   is indexed by a real input expression on a selected row. -/
theorem row_step {m : Nat} (row : m = 0 ∨ m = 1 ∨ m = n)
    (hp : toggle p = true) (endpoints : p ◇ q ≃ₛ doubledStrip m) :
    ∃ j, Walk (ThreeRows n) p q [j] ∧
      switches (longOnly n) [j] = decide (m = n) := by
  let x := p ◇ mirror (strip m)
  let j : Entry := (strip m, x)
  have left : firstEnd j ≃ₛ p := place p (strip m)
  have right : lastEnd j ≃ₛ q := by
    apply cancel (z := firstEnd j)
    exact (Eqv.swap _ _).trans ((end_sum j).trans
      (endpoints.symm.trans ((Eqv.pair left.symm (.refl _)).trans (.swap _ _))))
  have ne : ¬ x ≃ₛ c := by
    intro bad
    have eq : p ≃ₛ strip m :=
      left.symm.trans ((Eqv.pair bad (.refl _)).trans (first_neutral _))
    have off := (toggle_object _ _ eq).trans (strip_off m)
    rw [hp] at off
    cases off
  have ok : ThreeRows n j := by
    refine ⟨?_,ne⟩
    change strip m ≃ₛ c ∨ strip m ≃ₛ strip 1 ∨ strip m ≃ₛ strip n
    rcases row with h|h|h
    · exact .inl (by rw [h]; exact .refl _)
    · exact .inr (.inl (by rw [h]; exact .refl _))
    · exact .inr (.inr (by rw [h]; exact .refl _))
  have step := Walk.join (Walk.free (K := ThreeRows n) left.symm)
    (Walk.join (Walk.cross ok) (Walk.free right))
  refine ⟨j,step,?_⟩
  have eq : normal (strip m) = normal (strip n) ↔ m = n :=
    ⟨fun h => strip_injective ((normal_iff _ _).mpr h), fun h => congrArg (fun i => normal (strip i)) h⟩
  rw [switches, switches, Bool.xor_false, longOnly, toggle_object _ _ left, hp,
      Bool.and_true]
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (eq.trans decide_eq_true_iff.symm))

def landing (k : Nat) : Term := a ◇ doubledStrip k

theorem landing_on (k : Nat) : toggle (landing k) = true := by
  rw [landing, toggle, toggle_double (Eqv.refl (doubledStrip k))]
  rfl

theorem landing_next (k : Nat) :
    landing (k+1) ≃ₛ landing k ◇ doubledStrip 1 :=
  (Eqv.pair (.refl a) (block_add k 1)).trans (Eqv.assoc _ _ _).symm

theorem launch (k : Nat) :
    landing k ◇ mirror (landing k) ≃ₛ doubledStrip 0 :=
  (opposite _).trans cc.symm

theorem arrive (k : Nat) :
    mirror (landing k) ◇ landing (k+1) ≃ₛ doubledStrip 1 :=
  (Eqv.pair (.refl _) (landing_next k)).trans ((Eqv.assoc _ _ _).symm.trans
    ((Eqv.pair ((Eqv.swap _ _).trans (opposite _)) (.refl _)).trans (first_neutral _)))

theorem outward (hn : 2 ≤ n) (k : Nat) :
    ∃ L, Walk (ThreeRows n) (landing 0) (landing k) L ∧
      L.length = 2*k ∧ switches (longOnly n) L = false := by
  induction k with
  | zero => exact ⟨[],.free (.refl _),rfl,rfl⟩
  | succ k ih =>
    obtain ⟨J,hj,len,dark⟩ := ih
    obtain ⟨e,h₁,mark₁⟩ := row_step (n := n) (.inl rfl) (landing_on k) (launch k)
    have on := (toggle_pair (launch k)).symm.trans (landing_on k)
    obtain ⟨f,h₂,mark₂⟩ := row_step (n := n) (.inr (.inl rfl)) on (arrive k)
    refine ⟨J ++ ([e] ++ [f]),.join hj (.join h₁ h₂),by simp [len]; omega,?_⟩
    rw [switches_join, switches_join, dark, mark₁, mark₂]
    simp [show 0 ≠ n by omega, show 1 ≠ n by omega]

def finalCorner : Term := mirror a ◇ doubledStrip 1

theorem long_leg (hn : 2 ≤ n) :
    landing (n-1) ◇ finalCorner ≃ₛ doubledStrip n := by
  have eq := (shuffle a (doubledStrip (n-1)) (mirror a) (doubledStrip 1)).trans
    ((Eqv.pair (opposite a) (.refl _)).trans ((first_neutral _).trans (block_add _ _).symm))
  rw [show n-1+1 = n by omega] at eq
  exact eq

theorem closing_leg : finalCorner ◇ landing 0 ≃ₛ doubledStrip 1 := by
  have eq : landing 0 ≃ₛ a := (Eqv.pair (.refl a) cc).trans (neutral a)
  exact (Eqv.pair (.swap _ _) eq).trans (place (doubledStrip 1) a)

theorem exact_return (hn : 2 ≤ n) :
    ∃ L, Walk (ThreeRows n) (landing 0) (landing 0) L ∧
      L.length = 2*n ∧ switches (longOnly n) L = true := by
  obtain ⟨P,hp,len,dark⟩ := outward hn (n-1)
  obtain ⟨e,h₁,mark₁⟩ := row_step (.inr (.inr rfl)) (landing_on _) (long_leg hn)
  have on := (toggle_pair closing_leg).trans (landing_on _)
  obtain ⟨f,h₂,mark₂⟩ := row_step (n := n) (.inr (.inl rfl)) on closing_leg
  refine ⟨P ++ ([e] ++ [f]),.join hp (.join h₁ h₂),by simp [len]; omega,?_⟩
  rw [switches_join, switches_join, dark, mark₁, mark₂]
  simp [show 1 ≠ n by omega]

theorem complete_failure (hn : 2 ≤ n) :
    ¬ Realized (ThreeRows n) (longOnly n) := by
  obtain ⟨L,walk,_,lit⟩ := exact_return hn
  intro ok
  rw [realized_closed ok _ _ walk] at lit
  cases lit

theorem restrict_walk {K' : Kept} (h : Walk K p q L) (cover : ∀ e ∈ L, K' e) :
    Walk K' p q L := by
  induction h with
  | free eq => exact .free eq
  | cross _ => exact .cross (cover _ (by simp))
  | back _ ih => exact .back (ih (fun e he => cover e (List.mem_reverse.mpr he)))
  | join _ _ ih jh =>
    exact .join (ih (fun e he => cover e (List.mem_append.mpr (.inl he))))
      (jh (fun e he => cover e (List.mem_append.mpr (.inr he))))

theorem exact_failure (hn : 2 ≤ n) :
    ∃ J : List Entry, (∀ j ∈ J, ThreeRows n j) ∧ J.length = 2*n ∧
      ¬ Realized (fun j => j ∈ J) (longOnly n) := by
  obtain ⟨L,walk,len,lit⟩ := exact_return hn
  refine ⟨L,journey_subset (journey_of_walk walk),len,?_⟩
  intro ok
  have restricted := restrict_walk (K' := fun j => j ∈ L) walk (fun _ h => h)
  rw [realized_closed ok _ _ restricted] at lit
  cases lit

/-- The least failed joint request count for this complete table is 2n. -/
theorem subrecord_threshold (hn : 2 ≤ n) (budget : Nat) :
    (∀ J : List Entry, (∀ j ∈ J, ThreeRows n j) → J.length ≤ budget →
      Realized (fun j => j ∈ J) (longOnly n)) ↔ budget < 2*n := by
  constructor
  · intro safe
    obtain ⟨J,chosen,len,fail⟩ := exact_failure hn
    exact Nat.lt_of_not_ge (fun large => fail (safe J chosen (len ▸ large)))
  · intro small J chosen bound
    exact all_short_fit hn J chosen (Nat.lt_of_le_of_lt bound small)

/-- The obstruction persists at every proposed fixed test budget. -/
theorem unbounded_obstruction (budget : Nat) :
    ∃ n, 2 ≤ n ∧ Distinct [c, strip 1, strip n] ∧
      ¬ Realized (ThreeRows n) (longOnly n) ∧
      ∀ J : List Entry, (∀ j ∈ J, ThreeRows n j) → J.length ≤ budget →
        Realized (fun j => j ∈ J) (longOnly n) := by
  have hn : 2 ≤ budget+2 := by omega
  exact ⟨budget+2,hn,settings_distinct hn,complete_failure hn,
    (subrecord_threshold hn budget).mpr (by omega)⟩

/-- A positive control on the same full menu. -/
theorem complete_dark (n : Nat) : Realized (ThreeRows n) (fun _ => false) :=
  ⟨blank,one_answer.1,fun _ _ => rfl⟩

/-- Keep all alternative descriptions of a selected comparison, including
    its reverse and all equivalent spellings of its setting. -/
def CopiesOfEntries (J : List Entry) : Kept := fun j =>
  ∃ e ∈ J, SameEntry j.1 j.2 e.1 e.2

theorem copies_iff (n : Nat) (J : List Entry) :
    Realized (CopiesOfEntries J) (longOnly n) ↔
    Realized (fun j => j ∈ J) (longOnly n) := by
  constructor
  · rintro ⟨f,hf,eq⟩
    refine ⟨f,hf,fun j hj => ?_⟩
    exact eq j ⟨j,hj,.inl ⟨.refl _,.refl _⟩⟩
  · rintro ⟨f,hf,eq⟩
    refine ⟨f,hf,?_⟩
    rintro j ⟨e,he,same⟩
    have classes := (entry_iff _ _ _ _).mp same
    exact (bit_same hf classes.1 classes.2).trans ((eq e he).trans (longOnly_same n same).symm)

theorem unordered_threshold (hn : 2 ≤ n) (budget : Nat) :
    (∀ J : List Entry, (∀ j ∈ J, ThreeRows n j) → J.length ≤ budget →
      Realized (CopiesOfEntries J) (longOnly n)) ↔ budget < 2*n := by
  simp only [copies_iff]
  exact subrecord_threshold hn budget

end Splitting.Panels
