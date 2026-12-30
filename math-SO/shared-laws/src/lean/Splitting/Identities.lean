import Splitting.Fibres

namespace Splitting.Identities
open Splitting Splitting.Term Splitting.Marks Splitting.Panels

variable {n m : Nat} {f g : Term → Term} {d e x h : Term}

/-- A recursive polynomial bound for functions on written assemblies.
    At each base t the difference has a quotient of one lower bound.
    Neither coordinates nor division in a field are involved. -/
def DegreeAtMost : Nat → (Term → Term) → Prop
  | 0, f => ∀ t z, f z ≃ₛ f t
  | n + 1, f => ∀ t, ∃ q : Term → Term, DegreeAtMost n q ∧
      ∀ z, gap (f z) (f t) ≃ₛ act (gap z t) (q z)

theorem degree_constant (n : Nat) (u : Term) : DegreeAtMost n (fun _ => u) := by
  induction n generalizing u with
  | zero => exact fun _ _ => .refl _
  | succ n ih =>
    exact fun _ => ⟨fun _ => c, ih c, fun _ => (opposite u).trans (act_neutral _).symm⟩

theorem degree_congr (hf : DegreeAtMost n f) (eq : ∀ z, f z ≃ₛ g z) :
    DegreeAtMost n g := by
  cases n with
  | zero => exact fun t z => (eq z).symm.trans ((hf t z).trans (eq t))
  | succ n =>
    intro t
    obtain ⟨q, hq, data⟩ := hf t
    exact ⟨q, hq, fun z =>
      (Eqv.pair (eq z).symm (mirror_congr (eq t).symm)).trans (data z)⟩

theorem degree_raise (hf : DegreeAtMost n f) : DegreeAtMost (n + 1) f := by
  induction n generalizing f with
  | zero => exact degree_congr (degree_constant 1 (f c)) (fun z => hf z c)
  | succ n ih =>
    intro t
    obtain ⟨q, hq, data⟩ := hf t
    exact ⟨q, ih hq, data⟩

theorem degree_weaken (hf : DegreeAtMost n f) (le : n ≤ m) : DegreeAtMost m f := by
  induction le with
  | refl => exact hf
  | step _ ih => exact degree_raise ih

theorem degree_variable : DegreeAtMost 1 (fun z => z) := by
  intro t
  refine ⟨fun _ => a, degree_constant _ _, fun z => ?_⟩
  rw [act_mark]
  exact .refl _

theorem degree_join (hf : DegreeAtMost n f) (hg : DegreeAtMost n g) :
    DegreeAtMost n (fun z => f z ◇ g z) := by
  induction n generalizing f g with
  | zero => exact fun t z => .pair (hf t z) (hg t z)
  | succ n ih =>
    intro t
    obtain ⟨q, hq, qeq⟩ := hf t
    obtain ⟨r, hr, req⟩ := hg t
    refine ⟨fun z => q z ◇ r z, ih hq hr, fun z => ?_⟩
    exact (shuffle (f z) (g z) (mirror (f t)) (mirror (g t))).trans
      ((Eqv.pair (qeq z) (req z)).trans (join_data _ _ _).symm)

theorem degree_mirror (hf : DegreeAtMost n f) :
    DegreeAtMost n (fun z => mirror (f z)) := by
  induction n generalizing f with
  | zero => exact fun t z => mirror_congr (hf t z)
  | succ n ih =>
    intro t
    obtain ⟨q, hq, data⟩ := hf t
    exact ⟨fun z => mirror (q z), ih hq, fun z =>
      (mirror_congr (data z)).trans (must_reverse (lawful _) _).symm⟩

theorem gap_action (u x y : Term) :
    gap (act u x) (act u y) ≃ₛ act u (gap x y) :=
  (Eqv.pair (.refl _) (must_reverse (lawful u) y).symm).trans (join_data _ _ _).symm

theorem degree_scale (u : Term) (hf : DegreeAtMost n f) :
    DegreeAtMost n (fun z => act u (f z)) := by
  induction n generalizing f with
  | zero => exact fun t z => change_data u (hf t z)
  | succ n ih =>
    intro t
    obtain ⟨q, hq, data⟩ := hf t
    exact ⟨fun z => act u (q z), ih hq, fun z => (gap_action u _ _).trans
      ((change_data _ (data z)).trans (same_order (lawful _) (lawful _) _))⟩

theorem gap_product (x y u v : Term) :
    gap (act x y) (act u v) ≃ₛ act (gap x u) y ◇ act u (gap y v) :=
  (gap_chain _ (act u y) _).symm.trans (.pair
    (.pair (.refl _) (acted_mirror u y).symm) (gap_action _ _ _))

/-- Use the factorization of f at t and the (weakened) one of g.
    Only the first factor's bound needs to decrease for the induction. -/
theorem degree_product (hf : DegreeAtMost n f) (hg : DegreeAtMost m g) :
    DegreeAtMost (n + m) (fun z => act (f z) (g z)) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.zero_add]
    exact degree_congr (degree_scale (f c) hg) (fun z => change_code (hf z c) _)
  | succ n ih =>
    rw [Nat.succ_add]
    intro t
    obtain ⟨q, hq, qeq⟩ := hf t
    obtain ⟨r, hr, req⟩ := degree_raise hg t
    have hscale := degree_weaken (degree_scale (f t) hr) (Nat.le_add_left m n)
    refine ⟨fun z => act (q z) (g z) ◇ act (f t) (r z),
      degree_join (ih hq) hscale, fun z => ?_⟩
    have first := (change_code (qeq z) (g z)).trans (nesting_action _ _ _)
    have second := (change_data (f t) (req z)).trans
      (same_order (lawful (f t)) (lawful (gap z t)) _)
    exact (gap_product _ _ _ _).trans
      ((Eqv.pair first second).trans (join_data _ _ _).symm)

/-- One more distinct zero than the bound forces the function to vanish
    everywhere. The induction discards the base root before cancellation. -/
theorem enough_roots {L : List Term} (hf : DegreeAtMost n f) (sep : Distinct L)
    (enough : n < L.length) (roots : ∀ z ∈ L, f z ≃ₛ c) : ∀ z, f z ≃ₛ c := by
  induction n generalizing f L with
  | zero =>
    cases L with
    | nil => exact False.elim (Nat.not_lt_zero _ enough)
    | cons t L => exact fun z => (hf t z).trans (roots t (List.mem_cons_self ..))
  | succ n ih =>
    cases L with
    | nil => exact False.elim (Nat.not_lt_zero _ enough)
    | cons t L =>
      have ht := roots t (List.mem_cons_self ..)
      obtain ⟨fresh, rest⟩ := List.pairwise_cons.mp sep
      obtain ⟨q, hq, factor⟩ := hf t
      have zeros (z : Term) (hz : z ∈ L) : q z ≃ₛ c := by
        have rt := roots z (List.mem_cons_of_mem _ hz)
        have vanishes := (factor z).symm.trans ((offset_zero _ _).mpr (rt.trans ht.symm))
        exact ((no_zero _ _).mp vanishes).resolve_left
          (fun eq => fresh z hz ((offset_zero _ _).mp eq).symm)
      have all := ih hq rest (Nat.lt_of_succ_lt_succ enough) zeros
      intro z
      have zero := (factor z).trans ((change_data _ (all z)).trans (act_neutral _))
      exact ((offset_zero _ _).mp zero).trans ht

/-- The range contains any requested finite number of distinct assemblies.
    To add a new image point, try successively longer runs. -/
theorem image_points (hd : ¬ d ≃ₛ c) (k : Nat) :
    ∃ L : List Term, L.length = k ∧ Distinct L ∧ ∀ z ∈ L, ∃ p, act d p = z := by
  induction k with
  | zero => exact ⟨[], rfl, .nil, fun _ h => False.elim (List.not_mem_nil h)⟩
  | succ k ih =>
    obtain ⟨L, size, sep, all⟩ := ih
    obtain ⟨i, _, outside⟩ := escape hd c L
    let p := showForm (.pos (visit i))
    have fresh (y : Term) (hy : y ∈ L) : ¬ act d p ≃ₛ y :=
      fun eq => outside y hy (.inl ((neutral (act d p)).trans eq))
    refine ⟨act d p :: L, congrArg Nat.succ size, .cons fresh sep, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨p, rfl⟩
    · exact all z hz

theorem zero_on_image (hd : ¬ d ≃ₛ c) (hf : DegreeAtMost n f)
    (vanish : ∀ t, f (act d t) ≃ₛ c) : ∀ z, f z ≃ₛ c := by
  obtain ⟨L, size, sep, all⟩ := image_points hd (n + 1)
  apply enough_roots hf sep (size.symm ▸ Nat.lt_succ_self n)
  intro z hz
  obtain ⟨p, rfl⟩ := all z hz
  exact vanish p

/-- Syntax with variables of any type and no named object except C.
    The product has no named unit. -/
inductive SheetExpr (V : Type) where
  | var (i : V)
  | zero
  | pair (p q : SheetExpr V)
  | bar (p : SheetExpr V)
  | prod (p q : SheetExpr V)

variable {V : Type}

def interpret (d : Term) (X : V → Term) : SheetExpr V → Term
  | .var i => X i
  | .zero => c
  | .pair p q => interpret d X p ◇ interpret d X q
  | .bar p => mirror (interpret d X p)
  | .prod p q => law d (interpret d X p) (interpret d X q)

def IdentityAt (d : Term) (p q : SheetExpr V) : Prop :=
  ∀ X, interpret d X p ≃ₛ interpret d X q

def degreeBound : SheetExpr V → Nat
  | .var _ => 1
  | .zero => 0
  | .pair p q => max (degreeBound p) (degreeBound q)
  | .bar p => degreeBound p
  | .prod p q => degreeBound p + degreeBound q

theorem interpret_congr {X Y : V → Term} (d : Term) (eq : ∀ i, X i ≃ₛ Y i)
    (p : SheetExpr V) : interpret d X p ≃ₛ interpret d Y p := by
  induction p with
  | var i => exact eq i
  | zero => exact .refl _
  | pair _ _ hp hq => exact .pair hp hq
  | bar _ hp => exact mirror_congr hp
  | prod _ _ hp hq => exact change_data d ((change_code hp _).trans (change_data _ hq))

/-- On the reference sheet, simultaneous substitution z[Xᵢ] gives an
    explicit bound depending only on the shape of the expression. -/
theorem scaled_degree (X : V → Term) (p : SheetExpr V) :
    DegreeAtMost (degreeBound p) (fun z => interpret a (fun i => act z (X i)) p) := by
  induction p with
  | var i => exact degree_congr (degree_scale (X i) degree_variable) (fun z => interchange _ _)
  | zero => exact degree_constant _ _
  | pair p q hp hq =>
    exact degree_join (degree_weaken hp (Nat.le_max_left _ _))
      (degree_weaken hq (Nat.le_max_right _ _))
  | bar _ hp => exact degree_mirror hp
  | prod _ _ hp hq =>
    have result := degree_product hp hq
    exact result

theorem difference_degree (X : V → Term) (p q : SheetExpr V) :
    DegreeAtMost (max (degreeBound p) (degreeBound q))
      (fun z => gap (interpret a (fun i => act z (X i)) p)
        (interpret a (fun i => act z (X i)) q)) :=
  degree_join (degree_weaken (scaled_degree X p) (Nat.le_max_left _ _))
    (degree_weaken (degree_mirror (scaled_degree X q)) (Nat.le_max_right _ _))

theorem scale_product (d x y : Term) :
    act d (law d x y) ≃ₛ law a (act d x) (act d y) :=
  (change_data d (same_order (lawful d) (lawful x) y)).trans
    (nesting_action d x (act d y)).symm

/-- An isomorphism onto the range at C, with equality of classes reflected
    and every operation in the identity language preserved. -/
theorem image_isomorphism (hd : ¬ d ≃ₛ c) :
    AddMap (act d) ∧ (∀ x y, act d x ≃ₛ act d y ↔ x ≃ₛ y) ∧
    (∀ y, InFibre d c y ↔ ∃ x, act d x ≃ₛ y) ∧
    act d c ≃ₛ c ∧ (∀ x, act d (mirror x) ≃ₛ mirror (act d x)) ∧
    ∀ x y, act d (law d x y) ≃ₛ law a (act d x) (act d y) := by
  refine ⟨lawful d, faithful d hd, ?_, act_neutral d, must_reverse (lawful d), scale_product d⟩
  intro y
  exact ⟨fun ⟨x, hx⟩ => ⟨x, (neutral _).symm.trans hx⟩,
    fun ⟨x, hx⟩ => ⟨x, (neutral _).trans hx⟩⟩

theorem interpret_scale (d : Term) (X : V → Term) (p : SheetExpr V) :
    act d (interpret d X p) ≃ₛ interpret a (fun i => act d (X i)) p := by
  induction p with
  | var _ => exact .refl _
  | zero => exact act_neutral d
  | pair _ _ hp hq => exact (join_data _ _ _).trans (.pair hp hq)
  | bar _ hp => exact (must_reverse (lawful d) _).trans (mirror_congr hp)
  | prod _ _ hp hq =>
    exact (scale_product d _ _).trans ((change_code hp _).trans (change_data _ hq))

theorem identity_on_image {p q : SheetExpr V} (valid : IdentityAt d p q)
    (X : V → Term) (t : Term) :
    interpret a (fun i => act (act d t) (X i)) p ≃ₛ
      interpret a (fun i => act (act d t) (X i)) q := by
  let Y (i : V) := act t (X i)
  have move (w : SheetExpr V) : interpret a (fun i => act (act d t) (X i)) w ≃ₛ
      act d (interpret d Y w) :=
    (interpret_congr a (fun i => nesting_action d t (X i)) w).trans
      (interpret_scale d Y w).symm
  exact (move p).trans ((change_data _ (valid Y)).trans (move q).symm)

/-- Reflection at every tuple in the reference product requires the root
    argument. Restriction from the reference product needs only injectivity. -/
theorem identity_reference (hd : ¬ d ≃ₛ c) (p q : SheetExpr V) :
    IdentityAt d p q ↔ IdentityAt a p q := by
  constructor
  · intro valid X
    have zeros := zero_on_image hd (difference_degree X p q)
      (fun t => (offset_zero _ _).mpr (identity_on_image valid X t))
    exact (offset_zero _ _).mp (zeros a)
  · intro valid X
    apply (faithful d hd _ _).mp
    exact (interpret_scale d X p).trans ((valid _).trans (interpret_scale d X q).symm)

/-- Every pair of nonneutral coefficients has exactly the same parameter-free
    identities, for an arbitrary variable type and any two finite expressions. -/
theorem same_identities (hd : ¬ d ≃ₛ c) (he : ¬ e ≃ₛ c) (p q : SheetExpr V) :
    IdentityAt d p q ↔ IdentityAt e p q :=
  (identity_reference hd p q).trans (identity_reference he p q).symm

/-- The nonneutral hypothesis is sharp. -/
theorem collapsed_square (d : Term) :
    IdentityAt d (.prod (.var ()) (.var ())) .zero ↔ d ≃ₛ c := by
  constructor
  · intro all
    have eq : law d a a ≃ₛ c := all (fun _ => a)
    rw [observe_mark] at eq
    exact eq
  · intro eq X
    exact change_code eq _

/- Existential statements can see more than identities. A fixed instruction h
   expands into the same syntax using only the variable, C, pairing and bar. -/
def actionExpr (p : SheetExpr V) : Term → SheetExpr V
  | a => p
  | b => .bar p
  | c => .zero
  | u ◇ v => .pair (actionExpr p u) (actionExpr p v)

theorem interpret_action (d : Term) (X : V → Term) (p : SheetExpr V) (h : Term) :
    interpret d X (actionExpr p h) = act h (interpret d X p) := by
  induction h with
  | join _ _ ih jh => rw [actionExpr, interpret, ih, jh, join_code]
  | _ => rfl

def ScalarWitness (d h : Term) : Prop :=
  ∃ x, ¬ x ≃ₛ c ∧ law d x x ≃ₛ act h x

theorem scalar_language (d h : Term) :
    ScalarWitness d h ↔ ∃ X : Unit → Term, ¬ interpret d X (.var ()) ≃ₛ c ∧
      interpret d X (.prod (.var ()) (.var ())) ≃ₛ
        interpret d X (actionExpr (.var ()) h) := by
  constructor
  · rintro ⟨x, hx, ok⟩
    refine ⟨fun _ => x, hx, ?_⟩
    rw [interpret_action]
    exact ok
  · rintro ⟨X, hx, ok⟩
    rw [interpret_action] at ok
    exact ⟨X (), hx, ok⟩

theorem scalar_cancel (hx : ¬ x ≃ₛ c) (d h : Term) :
    law d x x ≃ₛ act h x ↔ act d x ≃ₛ h := by
  constructor
  · intro eq
    apply (faithful x hx _ _).mp
    exact (interchange _ _).trans ((nesting_action d x x).trans (eq.trans (interchange _ _)))
  · intro eq
    exact (nesting_action d x x).symm.trans (change_code eq _)

theorem scalar_witness_iff (d h : Term) :
    ScalarWitness d h ↔ ∃ x, ¬ x ≃ₛ c ∧ act d x ≃ₛ h :=
  ⟨fun ⟨x, hx, eq⟩ => ⟨x, hx, (scalar_cancel hx _ _).mp eq⟩,
   fun ⟨x, hx, eq⟩ => ⟨x, hx, (scalar_cancel hx _ _).mpr eq⟩⟩

theorem nonzero_idempotent_iff_unit (d : Term) :
    (∃ x, ¬ x ≃ₛ c ∧ law d x x ≃ₛ x) ↔ HasUnit d := by
  have test (u : Term) : UnitAt (law d) u ↔ act d u ≃ₛ a := by
    rw [test_unit (bilinear d), observe_mark]
  change ScalarWitness d a ↔ _
  rw [scalar_witness_iff]
  constructor
  · rintro ⟨x, _, eq⟩
    exact ⟨x, (test x).mpr eq⟩
  · rintro ⟨x, unit⟩
    have eq := (test x).mp unit
    exact ⟨x, fun zero => distinct_letters.2.2
      (eq.symm.trans ((change_data d zero).trans (act_neutral d))), eq⟩

theorem changed_idempotents :
    (∃ x, ¬ x ≃ₛ c ∧ law a x x ≃ₛ x) ∧
    ¬ (∃ x, ¬ x ≃ₛ c ∧ law (a ◇ a) x x ≃ₛ x) := by
  rw [nonzero_idempotent_iff_unit, nonzero_idempotent_iff_unit, unit_letter, unit_letter]
  exact ⟨.inl (.refl _), double_not_letter a⟩

theorem scalar_self (d : Term) : ScalarWitness d d := by
  apply (scalar_witness_iff _ _).mpr
  exact ⟨a, distinct_letters.2.2, by rw [act_mark]; exact .refl _⟩

theorem scalar_transport (same : SameTest d e) (witness : ScalarWitness d h) :
    ScalarWitness e h := by
  obtain ⟨u, hu, eq⟩ := (scalar_witness_iff _ _).mp witness
  apply (scalar_witness_iff _ _).mpr
  rcases same with direct|rev
  · exact ⟨u, hu, (change_code direct.symm _).trans eq⟩
  · have flipped : ¬ mirror u ≃ₛ c := by
      intro zero
      have bad := mirror_congr zero
      rw [reverse_twice] at bad
      exact hu bad
    exact ⟨mirror u, flipped, (must_reverse (lawful e) u).trans
      ((acted_mirror e u).symm.trans ((change_code rev.symm u).trans eq))⟩

/-- Two mutually successful preimage tests already identify the coefficient
    up to reversal. There is no assumption that d or e is a letter. -/
theorem mutual_scalars (de : ScalarWitness d e) (ed : ScalarWitness e d) :
    SameTest d e := by
  obtain ⟨u, _, hu⟩ := (scalar_witness_iff _ _).mp de
  obtain ⟨v, _, hv⟩ := (scalar_witness_iff _ _).mp ed
  letI : Decidable (d ≃ₛ c) := decidable_of_iff _ (normal_iff d c).symm
  by_cases hd : d ≃ₛ c
  · exact .inl (hd.trans ((change_code hd u).symm.trans hu))
  have one : act d (act u v) ≃ₛ act d a := by
    rw [act_mark]
    exact (nesting_action d u v).symm.trans ((change_code hu v).trans hv)
  rcases (build_mark _ _).mp ((faithful d hd _ _).mp one) with ⟨_, pos⟩|⟨_, neg⟩
  · have eq := hv.symm.trans (change_data e pos)
    rw [act_mark] at eq
    exact .inl eq
  · have eq := hv.symm.trans (change_data e neg)
    rw [act_reverse] at eq
    exact .inr eq

theorem scalar_profiles_iff (d e : Term) :
    (∀ h, ScalarWitness d h ↔ ScalarWitness e h) ↔ SameTest d e := by
  constructor
  · intro same
    exact mutual_scalars ((same e).mpr (scalar_self e)) ((same d).mp (scalar_self d))
  · intro matchDE h
    have matchED : SameTest e d := by
      rcases matchDE with eq|eq
      · exact .inl eq.symm
      · have rev := (mirror_congr eq).symm
        rw [reverse_twice] at rev
        exact .inr rev
    exact ⟨scalar_transport matchDE, scalar_transport matchED⟩

/-- A fixed written instruction can always be replaced by an equivalent one. -/
theorem scalar_target {u v : Term} (eq : u ≃ₛ v) (d : Term) :
    ScalarWitness d u ↔ ScalarWitness d v := by
  rw [scalar_witness_iff, scalar_witness_iff]
  exact ⟨fun ⟨x, hx, hit⟩ => ⟨x, hx, hit.trans eq⟩,
    fun ⟨x, hx, hit⟩ => ⟨x, hx, hit.trans eq.symm⟩⟩

theorem scalar_reflect (d h : Term) : ScalarWitness d (mirror h) ↔ ScalarWitness d h := by
  have turn (k : Term) (data : ScalarWitness d k) : ScalarWitness d (mirror k) := by
    obtain ⟨u, hu, hit⟩ := (scalar_witness_iff _ _).mp data
    apply (scalar_witness_iff _ _).mpr
    refine ⟨mirror u, ?_, (must_reverse (lawful d) u).trans (mirror_congr hit)⟩
    intro zero
    have bad := mirror_congr zero
    rw [reverse_twice] at bad
    exact hu bad
  exact ⟨fun data => by simpa only [reverse_twice] using turn _ data, turn h⟩

theorem no_neutral_witness (hd : ¬ d ≃ₛ c) : ¬ ScalarWitness d c := by
  intro data
  obtain ⟨u, hu, hit⟩ := (scalar_witness_iff _ _).mp data
  exact hu (((no_zero d u).mp hit).resolve_left hd)

/-- Positive repetitions alone suffice, as in the paper's family P_h. -/
theorem run_profiles_iff (hd : ¬ d ≃ₛ c) (he : ¬ e ≃ₛ c) :
    (∀ r : Run, ScalarWitness d (runOf a r) ↔ ScalarWitness e (runOf a r)) ↔
      SameTest d e := by
  refine ⟨fun same => (scalar_profiles_iff d e).mp ?_,
    fun eq r => (scalar_profiles_iff d e).mpr eq _⟩
  intro k
  rw [scalar_target (reduces k) d, scalar_target (reduces k) e]
  cases normal k with
  | mid => exact iff_of_false (no_neutral_witness hd) (no_neutral_witness he)
  | pos r => exact same r
  | neg r =>
    change ScalarWitness d (runOf (mirror a) r) ↔ ScalarWitness e (runOf (mirror a) r)
    rw [← mirror_run a r, scalar_reflect, scalar_reflect]
    exact same r

/- Fixed assemblies as parameters. The syntax uses a separate sort of leaves
   for names whose meanings are fixed throughout the universal comparison. -/
def productCount : SheetExpr V → Nat
  | .var _ | .zero => 0
  | .pair p q => productCount p + productCount q
  | .bar p => productCount p
  | .prod p q => 1 + (productCount p + productCount q)

theorem coefficient_degree (X : V → Term) (p : SheetExpr V) :
    DegreeAtMost (productCount p) (fun z => interpret z X p) := by
  induction p with
  | var i => exact degree_constant _ _
  | zero => exact degree_constant _ _
  | pair p q hp hq =>
    exact degree_join (degree_weaken hp (Nat.le_add_right _ _))
      (degree_weaken hq (Nat.le_add_left _ _))
  | bar _ hp => exact degree_mirror hp
  | prod _ _ hp hq =>
    have bound := degree_product degree_variable (degree_product hp hq)
    exact bound

def NamedIdentity (d : Term) (p q : SheetExpr (V ⊕ Term)) : Prop :=
  ∀ X : V → Term, interpret d (Sum.elim X id) p ≃ₛ interpret d (Sum.elim X id) q

/-- If a named equation holds at more inequivalent coefficients than the
    larger product count, it holds at every coefficient, including C. -/
theorem named_identity_bound {L : List Term} (p q : SheetExpr (V ⊕ Term))
    (sep : Distinct L) (enough : max (productCount p) (productCount q) < L.length)
    (valid : ∀ z ∈ L, NamedIdentity z p q) : ∀ z, NamedIdentity z p q := by
  intro z X
  let Y := Sum.elim X (id : Term → Term)
  have degree : DegreeAtMost (max (productCount p) (productCount q))
      (fun t => gap (interpret t Y p) (interpret t Y q)) :=
    degree_join (degree_weaken (coefficient_degree Y p) (Nat.le_max_left _ _))
      (degree_weaken (degree_mirror (coefficient_degree Y q)) (Nat.le_max_right _ _))
  have roots := enough_roots degree sep enough
    (fun t ht => (offset_zero _ _).mpr (valid t ht X))
  exact (offset_zero _ _).mp (roots z)

/-- One product and one fixed parameter can isolate a single coefficient. -/
theorem named_mark (d : Term) :
    NamedIdentity (V := Empty) d
      (.prod (.var (.inr a)) (.var (.inr a))) (.var (.inr a)) ↔ d ≃ₛ a := by
  constructor
  · intro valid
    have eq : law d a a ≃ₛ a := valid Empty.elim
    rw [observe_mark] at eq
    exact eq
  · intro eq _
    change law d a a ≃ₛ a
    rw [observe_mark]
    exact eq

end Splitting.Identities
