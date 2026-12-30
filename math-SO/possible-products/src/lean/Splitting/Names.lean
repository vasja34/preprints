import Splitting.Erase

namespace Splitting.Marks
open Splitting Splitting.Term

def gap (v w : Term) : Term := v ◇ mirror w

def Incident (u x p : Term) : Prop := p ≃ₛ x ◇ u ∨ p ≃ₛ mirror x ◇ u

def Edge (u x p q : Term) : Prop :=
  (p ≃ₛ x ◇ u ∧ q ≃ₛ mirror x ◇ u) ∨ (p ≃ₛ mirror x ◇ u ∧ q ≃ₛ x ◇ u)

def Triangle (u v w x y z : Term) : Prop :=
  ∃ p q r, ¬ p ≃ₛ q ∧ ¬ p ≃ₛ r ∧ ¬ q ≃ₛ r ∧
    Edge u x p q ∧ Edge v y p r ∧ Edge w z q r

def Three (u v w : Term) : Prop := ¬ u ≃ₛ v ∧ ¬ u ≃ₛ w ∧ ¬ v ≃ₛ w

def Nonloops (x y z : Term) : Prop := ¬ x ≃ₛ c ∧ ¬ y ≃ₛ c ∧ ¬ z ≃ₛ c

def Inputs (u v w x y z : Term) : Prop :=
  SameTest x (gap v w) ∧ SameTest y (gap u w) ∧ SameTest z (gap u v)

def parity (f : Reader) (u v w x y z : Term) : Bool :=
  xor (xor (bit f u x) (bit f v y)) (bit f w z)

def Universal (u v w x y z : Term) : Prop :=
  ∀ f : Reader, Respects f → parity f u v w x y z = false

def Singles (u v w x y z : Term) : Prop :=
  ∀ p, parity (point p) u v w x y z = false

variable {u v w x y z p q r : Term}

theorem edge_first (e : Edge u x p q) : Incident u x p :=
  e.imp And.left And.left

theorem edge_second (e : Edge u x p q) : Incident u x q :=
  e.symm.imp And.right And.right

theorem edge_ne (e : Edge u x p q) (hx : ¬ x ≃ₛ c) : ¬ p ≃ₛ q := by
  intro h
  apply hx
  apply (fixed x).mp
  rcases e with ⟨ep, eq⟩|⟨ep, eq⟩
  · exact cancel (ep.symm.trans (h.trans eq))
  · exact cancel (eq.symm.trans (h.symm.trans ep))

theorem edge_mid (e : Edge u x p q) : p ◇ q ≃ₛ u ◇ u := by
  have a : (x ◇ u) ◇ (mirror x ◇ u) ≃ₛ u ◇ u :=
    (shuffle x u (mirror x) u).trans
      ((Eqv.pair (opposite x) (.refl _)).trans (first_neutral _))
  rcases e with ⟨ep, eq⟩|⟨ep, eq⟩
  · exact (Eqv.pair ep eq).trans a
  · exact (Eqv.pair ep eq).trans ((Eqv.swap _ _).trans a)

theorem two_hits (hp : Incident u x p) (hq : Incident u x q) (ne : ¬ p ≃ₛ q) :
    Edge u x p q := by
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · exact False.elim (ne (hp.trans hq.symm))
  · exact .inl ⟨hp, hq⟩
  · exact .inr ⟨hp, hq⟩
  · exact False.elim (ne (hp.trans hq.symm))

theorem single_hit (hx : ¬ x ≃ₛ c) :
    bit (point p) u x = true ↔ Incident u x p := by
  have apart : ¬ x ◇ u ≃ₛ mirror x ◇ u := fun h => hx ((fixed x).mp (cancel h))
  have flip (t : Term) : p ≃ₛ t ↔ point p t = true :=
    ⟨fun h => (point_at _ _).mpr h.symm, fun h => ((point_at _ _).mp h).symm⟩
  have unique : ¬ (point p (x ◇ u) = true ∧ point p (mirror x ◇ u) = true) :=
    fun h => apart (((flip _).mpr h.1).symm.trans ((flip _).mpr h.2))
  rw [Incident, flip, flip, bit]
  revert unique
  cases point p (x ◇ u) <;> cases point p (mirror x ◇ u) <;> decide

theorem one_other {i j k : Bool} (h : xor (xor i j) k = false) (hi : i = true) :
    (j = true ∧ k = false) ∨ (j = false ∧ k = true) := by
  revert h hi
  cases i <;> cases j <;> cases k <;> decide

theorem finish_triangle (huv : ¬ u ≃ₛ v) (n : Nonloops x y z)
    (h : Singles u v w x y z) (a₁ : Edge u x p q) (a₂ : Incident v y p) :
    Triangle u v w x y z := by
  obtain ⟨r, b₁⟩ : ∃ r, Edge v y p r := by
    rcases a₂ with hp|hp
    · exact ⟨_, .inl ⟨hp, .refl _⟩⟩
    · exact ⟨_, .inr ⟨hp, .refl _⟩⟩
  have pq := edge_ne a₁ n.1
  have pr := edge_ne b₁ n.2.1
  have qr : ¬ q ≃ₛ r := fun e =>
    huv ((double_cancel _ _).mp ((edge_mid a₁).symm.trans
      ((Eqv.pair (.refl p) e).trans (edge_mid b₁))))
  have atQ : Incident w z q := by
    have lit := (single_hit n.1).mpr (edge_second a₁)
    rcases one_other (h q) lit with ⟨hv, _⟩|⟨_, hw⟩
    · have b₂ := two_hits a₂ ((single_hit n.2.1).mp hv) pq
      exact False.elim (huv ((double_cancel _ _).mp
        ((edge_mid a₁).symm.trans (edge_mid b₂))))
    · exact (single_hit n.2.2).mp hw
  have atR : Incident w z r := by
    have lit := (single_hit n.2.1).mpr (edge_second b₁)
    have dark : bit (point r) u x ≠ true := by
      intro e
      have k := two_hits (edge_first a₁) ((single_hit n.1).mp e) pr
      have eq := (edge_mid a₁).trans (edge_mid k).symm
      exact qr (cancel ((Eqv.swap _ _).trans (eq.trans (.swap _ _))))
    have next : bit (point r) w z = true := by
      have e := h r
      rw [parity, lit, (Bool.not_eq_true _).mp dark] at e
      cases he : bit (point r) w z
      · rw [he] at e
        cases e
      · rfl
    exact (single_hit n.2.2).mp next
  exact ⟨p, q, r, pq, pr, qr, a₁, b₁, two_hits atQ atR qr⟩

theorem singles_triangle (d : Three u v w) (n : Nonloops x y z)
    (h : Singles u v w x y z) : Triangle u v w x y z := by
  let p := x ◇ u
  let q := mirror x ◇ u
  have ep : Edge u x p q := .inl ⟨.refl _, .refl _⟩
  have eq : Edge u x q p := .inr ⟨.refl _, .refl _⟩
  rcases one_other (h p) ((single_hit n.1).mpr (edge_first ep)) with ⟨hv, _⟩|⟨_, hw⟩
  · exact finish_triangle d.1 n h ep ((single_hit n.2.1).mp hv)
  rcases one_other (h q) ((single_hit n.1).mpr (edge_first eq)) with ⟨hv, _⟩|⟨_, hw'⟩
  · exact finish_triangle d.1 n h eq ((single_hit n.2.1).mp hv)
  · have k := two_hits ((single_hit n.2.2).mp hw) ((single_hit n.2.2).mp hw') (edge_ne ep n.1)
    exact False.elim (d.2.1 ((double_cancel _ _).mp ((edge_mid ep).symm.trans (edge_mid k))))

theorem gap_reverse (v w : Term) : mirror (gap v w) ≃ₛ gap w v := by
  rw [gap, mirror, reverse_twice]
  exact .swap _ _

theorem endpoint (u v w : Term) : gap v w ◇ u ≃ₛ (u ◇ v) ◇ mirror w :=
  (Eqv.swap _ _).trans (Eqv.assoc _ _ _).symm

theorem corner (h₁ : p ◇ q ≃ₛ u ◇ u) (h₂ : p ◇ r ≃ₛ v ◇ v)
    (h₃ : q ◇ r ≃ₛ w ◇ w) : p ≃ₛ gap v w ◇ u := by
  have eq : p ◇ w ≃ₛ u ◇ v := by
    apply (double_cancel _ _).mp
    exact (shuffle p w p w).trans
      ((Eqv.pair (.refl _) h₃.symm).trans ((shuffle p p q r).trans
        ((Eqv.pair h₁ h₂).trans (shuffle u u v v))))
  exact (undo_common p w).symm.trans
    ((Eqv.pair eq (.refl _)).trans (endpoint u v w).symm)

theorem label_from {d : Term} (e : Edge u x p q) (hp : p ≃ₛ d ◇ u) :
    SameTest x d := by
  rcases e with ⟨e, _⟩|⟨e, _⟩
  · exact .inl (cancel (e.symm.trans hp))
  · have h := mirror_congr (cancel (e.symm.trans hp))
    rw [reverse_twice] at h
    exact .inr h

theorem triangle_inputs (h : Triangle u v w x y z) : Inputs u v w x y z := by
  obtain ⟨p, q, r, _, _, _, a₁, a₂, a₃⟩ := h
  have h₁ := edge_mid a₁
  have h₂ := edge_mid a₂
  have h₃ := edge_mid a₃
  exact ⟨label_from a₁ (corner h₁ h₂ h₃),
    label_from a₂ (corner h₂ h₁ ((Eqv.swap _ _).trans h₃)),
    label_from a₃ (corner h₃ ((Eqv.swap _ _).trans h₁) ((Eqv.swap _ _).trans h₂))⟩

theorem corner_bit {f : Reader} (hf : Respects f) (u v w : Term) :
    bit f u (gap v w) = xor (f ((u ◇ v) ◇ mirror w)) (f ((u ◇ w) ◇ mirror v)) := by
  rw [bit, hf _ _ (endpoint u v w),
    hf _ _ ((Eqv.pair (gap_reverse v w) (.refl u)).trans (endpoint u w v))]

theorem cyclic_xor (i j k : Bool) : xor (xor (xor i j) (xor i k)) (xor j k) = false := by
  cases i <;> cases j <;> cases k <;> rfl

theorem inputs_universal (h : Inputs u v w x y z) : Universal u v w x y z := by
  intro f hf
  rw [parity, bit_same hf (.refl u) h.1, bit_same hf (.refl v) h.2.1,
    bit_same hf (.refl w) h.2.2, corner_bit hf, corner_bit hf, corner_bit hf,
    hf _ _ (.pair (.swap v u) (.refl _)), hf _ _ (.pair (.swap w u) (.refl _)),
    hf _ _ (.pair (.swap w v) (.refl _)), cyclic_xor]

theorem triangle_iff (d : Three u v w) (n : Nonloops x y z) :
    Universal u v w x y z ↔ Triangle u v w x y z :=
  ⟨fun h => singles_triangle d n (fun p => h _ (point_ok p)),
    fun h => inputs_universal (triangle_inputs h)⟩

theorem inputs_iff (d : Three u v w) (n : Nonloops x y z) :
    Universal u v w x y z ↔ Inputs u v w x y z :=
  ⟨fun h => triangle_inputs ((triangle_iff d n).mp h), inputs_universal⟩

theorem singleton_iff (d : Three u v w) (n : Nonloops x y z) :
    Singles u v w x y z ↔ Universal u v w x y z :=
  ⟨fun h => (triangle_iff d n).mpr (singles_triangle d n h), fun h p => h _ (point_ok p)⟩

theorem gap_test (u v w : Term) :
    Universal u v w (gap v w) (gap u w) (gap u v) :=
  inputs_universal ⟨.inl (.refl _), .inl (.refl _), .inl (.refl _)⟩

theorem gap_nonloops (d : Three u v w) :
    Nonloops (gap v w) (gap u w) (gap u v) :=
  ⟨fun h => d.2.2 ((offset_zero _ _).mp h), fun h => d.2.1 ((offset_zero _ _).mp h),
    fun h => d.1 ((offset_zero _ _).mp h)⟩

/- A stable token type I is shared by both assignments. A record has the
   canonical zero extension at trivial inputs and repeats the value on all
   equivalent spellings and reflections. -/
variable {I : Type} {A B : I → Term}

def Separate (A : I → Term) : Prop := ∀ i j, A i ≃ₛ A j → i = j

def AtLeastThree (I : Type) : Prop := ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k

def Allows (A : I → Term) (F : I → Term → Bool) : Prop :=
  ∃ f : Reader, Respects f ∧ ∀ i x, F i x = bit f (A i) x

def SameRecords (A B : I → Term) : Prop :=
  ∀ F, Allows A F ↔ Allows B F

def SameLaws (A B : I → Term) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x y z, Nonloops x y z →
    (Universal (A i) (A j) (A k) x y z ↔ Universal (B i) (B j) (B k) x y z)

def Aligned (A B : I → Term) : Prop :=
  (∃ d, ∀ i, B i ≃ₛ A i ◇ d) ∨ (∃ d, ∀ i, B i ≃ₛ mirror (A i) ◇ d)

def Unsigned (A B : I → Term) : Prop :=
  ∀ i j, SameTest (gap (B i) (B j)) (gap (A i) (A j))

theorem agrees_law (h : ∀ F, Allows A F → Allows B F) (i j k : I)
    (hB : Universal (B i) (B j) (B k) x y z) : Universal (A i) (A j) (A k) x y z := by
  intro f hf
  obtain ⟨g, hg, e⟩ := h (fun t => bit f (A t)) ⟨f, hf, fun _ _ => rfl⟩
  change ∀ t x, bit f (A t) x = bit g (B t) x at e
  rw [parity, e i x, e j y, e k z]
  exact hB g hg

theorem records_laws (h : SameRecords A B) : SameLaws A B := by
  intro i j k _ _ _ _ _ _ _
  exact ⟨agrees_law (fun F => (h F).mpr) i j k, agrees_law (fun F => (h F).mp) i j k⟩

theorem three_slots (ha : Separate A) {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Three (A i) (A j) (A k) :=
  ⟨fun e => ij (ha _ _ e), fun e => ik (ha _ _ e), fun e => jk (ha _ _ e)⟩

theorem decide_token (ha : Separate A) (i j : I) :
    normal (A i) = normal (A j) ↔ i = j := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  exact ha _ _ ((normal_iff _ _).mpr e)

theorem third_slot (ha : Separate A) (slots : AtLeastThree I) (i j : I) :
    ∃ k, k ≠ i ∧ k ≠ j := by
  letI : DecidableEq I := fun t z => decidable_of_iff _ (decide_token ha t z)
  obtain ⟨p, q, r, pq, pr, qr⟩ := slots
  by_cases p₁ : p = i
  · by_cases q₂ : q = j
    · exact ⟨r, fun e => pr (p₁.trans e.symm), fun e => qr (q₂.trans e.symm)⟩
    · exact ⟨q, fun e => pq (p₁.trans e.symm), q₂⟩
  by_cases p₂ : p = j
  · by_cases q₁ : q = i
    · exact ⟨r, fun e => qr (q₁.trans e.symm), fun e => pr (p₂.trans e.symm)⟩
    · exact ⟨q, q₁, fun e => pq (p₂.trans e.symm)⟩
  exact ⟨p, p₁, p₂⟩

theorem laws_unsigned (ha : Separate A) (hb : Separate B) (slots : AtLeastThree I)
    (h : SameLaws A B) : Unsigned A B := by
  letI : DecidableEq I := fun t z => decidable_of_iff _ (decide_token ha t z)
  intro i j
  by_cases e : i = j
  · subst j
    exact .inl ((opposite _).trans (opposite _).symm)
  obtain ⟨k, ki, kj⟩ := third_slot ha slots i j
  have n := gap_nonloops (three_slots hb ki kj e)
  have law := (h k i j ki kj e _ _ _ n).mpr (gap_test _ _ _)
  exact ((inputs_iff (three_slots ha ki kj e) n).mp law).1

theorem gap_chain (u v w : Term) : gap u v ◇ gap v w ≃ₛ gap u w :=
  (Eqv.assoc _ _ _).symm.trans (.pair (place u v) (.refl _))

theorem directed_anchor (h : Unsigned A B) {i j : I} (ne : ¬ A j ≃ₛ A i)
    (e : gap (B j) (B i) ≃ₛ gap (A j) (A i)) (k : I) :
    gap (B k) (B i) ≃ₛ gap (A k) (A i) := by
  rcases h k i with yes|rev
  · exact yes
  rcases h k j with yes|flip
  · exact (gap_chain _ _ _).symm.trans ((Eqv.pair yes e).trans (gap_chain _ _ _))
  · have cross : mirror (gap (A k) (A j)) ◇ gap (A j) (A i) ≃ₛ
        mirror (gap (A k) (A j)) ◇ mirror (gap (A j) (A i)) :=
      (Eqv.pair flip.symm e.symm).trans ((gap_chain _ _ _).trans
        (rev.trans (mirror_congr (gap_chain _ _ _)).symm))
    have fix : gap (A j) (A i) ≃ₛ mirror (gap (A j) (A i)) :=
      cancel ((Eqv.swap _ _).trans (cross.trans (.swap _ _)))
    exact False.elim (ne ((offset_zero _ _).mp ((fixed _).mp fix)))

theorem translate_from (h : Unsigned A B) {i j : I} (ne : ¬ A j ≃ₛ A i)
    (e : gap (B j) (B i) ≃ₛ gap (A j) (A i)) : ∃ d, ∀ k, B k ≃ₛ A k ◇ d := by
  refine ⟨gap (B i) (A i), fun k => ?_⟩
  exact (place (B k) (B i)).symm.trans
    ((Eqv.pair (directed_anchor h ne e k) (.refl _)).trans
      ((Eqv.assoc _ _ _).trans (.pair (.refl _) (.swap _ _))))

theorem unsigned_aligned (ha : Separate A) (slots : AtLeastThree I)
    (h : Unsigned A B) : Aligned A B := by
  obtain ⟨j, i, _, ji, _, _⟩ := slots
  have ne : ¬ A j ≃ₛ A i := fun e => ji (ha _ _ e)
  rcases h j i with e|e
  · exact .inl (translate_from h ne e)
  · let C : I → Term := fun t => mirror (A t)
    have ne' : ¬ C j ≃ₛ C i := by
      intro bad
      have m := mirror_congr bad
      unfold C at m
      rw [reverse_twice, reverse_twice] at m
      exact ne m
    have h' : Unsigned C B := by
      intro t z
      rcases h t z with yes|rev
      · right
        change gap _ _ ≃ₛ mirror (mirror (gap (A t) (A z)))
        rw [reverse_twice]
        exact yes
      · exact .inl rev
    exact .inr (translate_from h' ne' e)

theorem aligned_reverse (h : Aligned A B) : Aligned B A := by
  rcases h with ⟨d, e⟩|⟨d, e⟩
  · exact .inl ⟨mirror d, fun i => (undo_common _ _).symm.trans (.pair (e i).symm (.refl _))⟩
  · right
    refine ⟨d, fun i => ?_⟩
    have eh := mirror_congr (e i)
    rw [mirror, reverse_twice] at eh
    exact (place _ _).symm.trans (.pair eh.symm (.refl _))

theorem transport_record (h : Aligned A B) {F : I → Term → Bool} (data : Allows B F) :
    Allows A F := by
  obtain ⟨f, hf, rows⟩ := data
  rcases h with ⟨d, e⟩|⟨d, e⟩
  · let g : Reader := fun t => f (t ◇ d)
    refine ⟨g, fun _ _ k => hf _ _ (.pair k (.refl d)), ?_⟩
    intro i x
    have atx (y : Term) : f (y ◇ B i) = g (y ◇ A i) :=
      hf _ _ ((Eqv.pair (.refl _) (e i)).trans (Eqv.assoc _ _ _).symm)
    rw [rows, bit, atx, atx]
    rfl
  · let g : Reader := fun t => f (mirror t ◇ d)
    refine ⟨g, fun _ _ k => hf _ _ (.pair (mirror_congr k) (.refl d)), ?_⟩
    intro i x
    have atx (y : Term) : f (mirror y ◇ B i) = g (y ◇ A i) :=
      hf _ _ ((Eqv.pair (.refl _) (e i)).trans (Eqv.assoc _ _ _).symm)
    rw [rows, ← bit_exchange f (B i) x, bit, atx, atx]
    rfl

theorem aligned_records (h : Aligned A B) : SameRecords A B :=
  fun _ => ⟨transport_record (aligned_reverse h), transport_record h⟩

theorem laws_iff_aligned (ha : Separate A) (hb : Separate B) (slots : AtLeastThree I) :
    SameLaws A B ↔ Aligned A B :=
  ⟨fun h => unsigned_aligned ha slots (laws_unsigned ha hb slots h),
    fun h => records_laws (aligned_records h)⟩

theorem records_iff_aligned (ha : Separate A) (hb : Separate B) (slots : AtLeastThree I) :
    SameRecords A B ↔ Aligned A B :=
  ⟨fun h => (laws_iff_aligned ha hb slots).mp (records_laws h), aligned_records⟩

theorem laws_complete (ha : Separate A) (hb : Separate B) (slots : AtLeastThree I) :
    SameLaws A B ↔ SameRecords A B :=
  (laws_iff_aligned ha hb slots).trans (records_iff_aligned ha hb slots).symm

def ends (u v w x y z : Term) : List Term :=
  [x ◇ u, mirror x ◇ u, y ◇ v, mirror y ◇ v, z ◇ w, mirror z ◇ w]

theorem check_ends (h : ∀ t ∈ ends u v w x y z, parity (point t) u v w x y z = false) :
    Singles u v w x y z := by
  intro p
  by_cases hit : ∃ t ∈ ends u v w x y z, normal t = normal p
  · obtain ⟨t, ht, e⟩ := hit
    have eq : point t = point p := by funext k; simp [point, e]
    rw [← eq]
    exact h _ ht
  · have dark (t : Term) (ht : t ∈ ends u v w x y z) : point p t = false :=
      (Bool.not_eq_true _).mp (fun k => hit ⟨t, ht, (normal_iff _ _).mp ((point_at _ _).mp k)⟩)
    rw [parity, bit, bit, bit, dark (x ◇ u) (by simp [ends]),
      dark (mirror x ◇ u) (by simp [ends]), dark (y ◇ v) (by simp [ends]),
      dark (mirror y ◇ v) (by simp [ends]), dark (z ◇ w) (by simp [ends]),
      dark (mirror z ◇ w) (by simp [ends])]
    rfl

/-- The three entries predicted by B give an actual failed test on A when
    the indicated pair gap differs, up to reflection. -/
theorem distinguish_at (ha : Separate A) (hb : Separate B) {i j k : I}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (bad : ¬ SameTest (gap (B j) (B k)) (gap (A j) (A k))) :
    let x := gap (B j) (B k)
    let y := gap (B i) (B k)
    let z := gap (B i) (B j)
    Nonloops x y z ∧ Universal (B i) (B j) (B k) x y z ∧
    ∃ p ∈ ends (A i) (A j) (A k) x y z, parity (point p) (A i) (A j) (A k) x y z = true := by
  have n := gap_nonloops (three_slots hb ij ik jk)
  refine ⟨n, gap_test _ _ _, ?_⟩
  apply Decidable.byContradiction
  intro fail
  apply bad
  apply And.left
  apply triangle_inputs
  apply singles_triangle (three_slots ha ij ik jk) n
  apply check_ends
  intro t ht
  exact (Bool.not_eq_true _).mp (fun e => fail ⟨t, ht, e⟩)

/- The two-token boundary. Charge each unordered edge by its freely prescribed
   comparison bit. The loop charge is zero. -/
def ValidRow (f : Reader) : Prop :=
  (∀ x y, SameTest x y → f x = f y) ∧ (∀ x, x ≃ₛ c → f x = false)

structure Lane where
  center : Term
  charge : Reader
  ok : ValidRow charge

def Step (U : Lane) (x y : Term) (b : Bool) : Prop :=
  x ◇ y ≃ₛ U.center ◇ U.center ∧ b = U.charge (gap x U.center)

variable {U V W : Lane} {d e f : Bool} {n : Nat}

theorem reverse_step (h : Step U x y d) : Step U y x d := by
  have k : gap x U.center ◇ gap y U.center ≃ₛ c :=
    (shuffle _ _ _ _).trans
      ((Eqv.pair h.1 (.refl _)).trans (opposite (U.center ◇ U.center)))
  exact ⟨(Eqv.swap _ _).trans h.1,
    h.2.trans (U.ok.1 _ _ (.inr (inverse_unique k))).symm⟩

theorem step_start (h : Step U x y d) (k : p ≃ₛ x) : Step U p y d :=
  ⟨(Eqv.pair k (.refl _)).trans h.1,
    h.2.trans (U.ok.1 _ _ (.inl (.pair k.symm (.refl _))))⟩

theorem step_end (h : Step U x y d) (k : p ≃ₛ y) : Step U x p d :=
  reverse_step (step_start (reverse_step h) k)

theorem step_unique (a₁ : Step U x y d) (a₂ : Step U x z e) :
    y ≃ₛ z ∧ d = e :=
  ⟨cancel ((Eqv.swap _ _).trans ((a₁.1.trans a₂.1.symm).trans (.swap _ _))),
    a₁.2.trans a₂.2.symm⟩

theorem step_loop (a₁ : Step U x y d) (h : x ≃ₛ y) : d = false := by
  have ctr := (double_cancel x U.center).mp ((Eqv.pair (.refl _) h).trans a₁.1)
  exact a₁.2.trans (U.ok.2 _ ((offset_zero _ _).mpr ctr))

theorem step_input (U : Lane) (t : Term) :
    Step U (t ◇ U.center) (mirror t ◇ U.center) (U.charge t) :=
  ⟨edge_mid (x := t) (.inl ⟨.refl _, .refl _⟩),
    U.ok.1 _ _ (.inl (undo_common _ _).symm)⟩

/-- A nonempty run of equal directed two-reflection displacements. -/
def Advance (U V : Lane) (x y : Term) : Prop :=
  ∃ r, y ≃ₛ runOf (jump U.center V.center) r ◇ x

theorem two_moves (h : Step U x y d) (k : Step V y z e) : Advance U V x z := by
  let t := jump U.center V.center
  have eq : t ◇ (U.center ◇ U.center) ≃ₛ V.center ◇ V.center :=
    (shuffle _ _ _ _).trans (.pair (place _ _) (place _ _))
  have eq' : z ◇ y ≃ₛ (t ◇ x) ◇ y :=
    (Eqv.swap _ _).trans (k.1.trans (eq.symm.trans
      ((Eqv.pair (.refl _) h.1.symm).trans (Eqv.assoc _ _ _).symm)))
  exact ⟨.tip, cancel eq'⟩

theorem advance_chain (h : Advance U V x y) (k : Advance U V y z) :
    Advance U V x z := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  exact ⟨stitch s r, hs.trans ((Eqv.pair (.refl _) hr).trans
    ((Eqv.assoc _ _ _).symm.trans (.pair (joining_runs _ _ _) (.refl _))))⟩

theorem advance_open (ne : ¬ U.center ≃ₛ V.center) (h : Advance U V x y) :
    ¬ x ≃ₛ y := by
  rintro xy
  obtain ⟨r, hr⟩ := h
  let t := jump U.center V.center
  have zero : runOf t r ≃ₛ c :=
    cancel (hr.symm.trans (xy.symm.trans (first_neutral x).symm))
  have code (s : Run) : act (showForm (.pos s)) t = runOf t s := by
    induction s with
    | tip => rfl
    | more s ih => exact congrArg (fun k => k ◇ t) ih
  rw [← code r] at zero
  rcases (no_zero _ _).mp zero with l|l
  · have no := (normal_iff _ _).mp l
    rw [normal_show] at no
    cases no
  · exact jump_nontrivial ne l

/-- Alternating nonempty walk, indexed by its first lane and length. -/
inductive Zig : Lane → Lane → Term → Term → Bool → Nat → Prop where
  | one {U V : Lane} {x y : Term} {d : Bool} : Step U x y d → Zig U V x y d 1
  | cons {U V : Lane} {x y z : Term} {d e : Bool} {n : Nat} : Step U x y d → Zig V U y z e n → Zig U V x z (xor d e) (n + 1)

/-- The last step can be split off with its lane known. -/
inductive LastStep : Lane → Lane → Lane → Term → Term → Bool → Nat → Prop where
  | one {U V W : Lane} {x y : Term} {d : Bool} : Step W x y d → LastStep U V W x y d 1
  | more {U V W : Lane} {x y z : Term} {d e : Bool} {n : Nat} :
    Zig U V x y d n → Step W y z e → LastStep U V W x z (xor d e) (n + 1)

theorem prepend_last (a₁ : Step U x y d) (h : LastStep V U W y z e n) :
    LastStep U V W x z (xor d e) (n + 1) := by
  cases h with
  | one a₂ => exact .more (.one a₁) a₂
  | more path a₂ =>
    rw [← Bool.xor_assoc]
    exact .more (.cons a₁ path) a₂

theorem zig_shape (h : Zig U V x y d n) :
    (Advance U V x y ∧ LastStep U V V x y d n) ∨
    ((∀ z e, Step V z x e → Advance V U z y) ∧ LastStep U V U x y d n) := by
  induction h with
  | one a₁ => exact .inr ⟨fun _ _ e => two_moves e a₁, .one a₁⟩
  | cons a₁ _ ih =>
    rcases ih with ⟨moves, last⟩|⟨moves, last⟩
    · exact .inr ⟨fun _ _ e => advance_chain (two_moves e a₁) moves, prepend_last a₁ last⟩
    · exact .inl ⟨moves _ _ a₁, prepend_last a₁ last⟩

theorem zig_closed_bound (k : Nat) (bound : n ≤ k)
    (ne : ¬ U.center ≃ₛ V.center) (h : Zig U V x y d n) (eq : x ≃ₛ y) : d = false := by
  induction k generalizing n U V x y d with
  | zero => cases h <;> cases bound
  | succ k ih =>
    cases h with
    | one a₁ => exact step_loop a₁ eq
    | cons a₁ tail =>
      rcases zig_shape tail with ⟨_, last⟩|⟨moves, _⟩
      · cases last with
        | one a₂ =>
          have e := (step_unique a₁ (step_start (reverse_step a₂) eq)).2
          rw [e, Bool.xor_self]
        | more pre a₂ =>
          obtain ⟨matchEnds, matchBits⟩ := step_unique a₁ (step_start (reverse_step a₂) eq)
          have dark := ih (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ bound))
            (fun k => ne k.symm) pre matchEnds
          rw [dark, Bool.false_xor, matchBits, Bool.xor_self]
      · exact False.elim (advance_open ne (moves _ _ a₁) eq)

theorem zig_closed (ne : ¬ U.center ≃ₛ V.center) (h : Zig U V x y d n) (eq : x ≃ₛ y) :
    d = false :=
  zig_closed_bound n (Nat.le_refl n) ne h eq

/-- General finite walk with the XOR accumulated along it. -/
inductive Travel (U V : Lane) : Term → Term → Bool → Prop where
  | done {x y : Term} : x ≃ₛ y → Travel U V x y false
  | via {x y z : Term} {d e : Bool} :
    (Step U x y d ∨ Step V x y d) → Travel U V y z e → Travel U V x z (xor d e)

def ReducedWalk (U V : Lane) (x y : Term) (b : Bool) : Prop :=
  (x ≃ₛ y ∧ b = false) ∨ (∃ n, Zig U V x y b n) ∨ (∃ n, Zig V U x y b n)

theorem reverse_lanes (h : ReducedWalk U V x y d) : ReducedWalk V U x y d :=
  h.imp_right Or.symm

theorem zig_start (h : Zig U V x y d n) (hp : p ≃ₛ x) : Zig U V p y d n := by
  cases h with
  | one s => exact .one (step_start s hp)
  | cons s tail => exact .cons (step_start s hp) tail

theorem prepend_walk (s : Step U x y d) (h : ReducedWalk U V y z e) :
    ReducedWalk U V x z (xor d e) := by
  rcases h with ⟨hy, rfl⟩|⟨n, h⟩|⟨n, h⟩
  · rw [Bool.xor_false]
    exact .inr (.inl ⟨1, .one (step_end s hy.symm)⟩)
  · cases h with
    | one t =>
      obtain ⟨k, b⟩ := step_unique (reverse_step s) t
      exact .inl ⟨k, by rw [b, Bool.xor_self]⟩
    | cons t tail =>
      obtain ⟨k, b⟩ := step_unique (reverse_step s) t
      rw [b, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
      exact .inr (.inr ⟨_, zig_start tail k⟩)
  · exact .inr (.inl ⟨_, .cons s h⟩)

theorem reduce_travel (h : Travel U V x y d) : ReducedWalk U V x y d := by
  induction h with
  | done h => exact .inl ⟨h, rfl⟩
  | via e _ ih =>
    rcases e with e|e
    · exact prepend_walk e ih
    · exact reverse_lanes (prepend_walk e (reverse_lanes ih))

theorem travel_closed (ne : ¬ U.center ≃ₛ V.center) (h : Travel U V x x d) : d = false := by
  rcases reduce_travel h with ⟨_, hz⟩|⟨_, h'⟩|⟨_, h'⟩
  · exact hz
  · exact zig_closed ne h' (.refl _)
  · exact zig_closed (fun k => ne k.symm) h' (.refl _)

theorem travel_start (h : Travel U V x y d) (e : p ≃ₛ x) : Travel U V p y d := by
  cases h with
  | done k => exact .done (e.trans k)
  | via s tail => exact .via (s.imp (fun h => step_start h e) (fun h => step_start h e)) tail

theorem travel_join (a₁ : Travel U V x y d) (a₂ : Travel U V y z e) :
    Travel U V x z (xor d e) := by
  induction a₁ with
  | done h =>
    rw [Bool.false_xor]
    exact travel_start a₂ h
  | via s _ ih =>
    rw [Bool.xor_assoc]
    exact .via s (ih a₂)

theorem travel_one (h : Step U x y d ∨ Step V x y d) : Travel U V x y d := by
  rw [← Bool.xor_false d]
  exact .via h (.done (.refl _))

theorem travel_reverse (h : Travel U V x y d) : Travel U V y x d := by
  induction h with
  | done h => exact .done h.symm
  | via s _ ih =>
    rw [Bool.xor_comm]
    exact travel_join ih (travel_one (s.imp reverse_step reverse_step))

theorem travel_unique (ne : ¬ U.center ≃ₛ V.center)
    (a₁ : Travel U V x y d) (a₂ : Travel U V x y e) : d = e := by
  have h := travel_closed ne (travel_join a₁ (travel_reverse a₂))
  revert h
  cases d <;> cases e <;> decide

/-- Classical witness construction. One basepoint for each connected component. -/
def component (U V : Lane) (x t : Term) : Prop := ∃ d, Travel U V x t d

noncomputable def basepoint (U V : Lane) (x : Term) : Term :=
  @Classical.epsilon Term ⟨c⟩ (component U V x)

theorem reaches_base (U V : Lane) (x : Term) : ∃ d, Travel U V x (basepoint U V x) d :=
  @Classical.epsilon_spec Term (component U V x) ⟨x, false, .done (.refl _)⟩

theorem common_base (h : Travel U V x y d) : basepoint U V x = basepoint U V y := by
  have same : component U V x = component U V y := by
    funext z
    apply propext
    constructor
    · rintro ⟨_, t⟩
      exact ⟨_, travel_join (travel_reverse h) t⟩
    · rintro ⟨_, t⟩
      exact ⟨_, travel_join h t⟩
  unfold basepoint
  rw [same]

noncomputable def paint (U V : Lane) : Reader := fun x => Classical.choose (reaches_base U V x)

theorem paint_path (U V : Lane) (x : Term) :
    Travel U V x (basepoint U V x) (paint U V x) :=
  Classical.choose_spec (reaches_base U V x)

theorem paint_difference (ne : ¬ U.center ≃ₛ V.center) (h : Travel U V x y d) :
    xor (paint U V x) (paint U V y) = d := by
  have endAt := paint_path U V y
  rw [← common_base h] at endAt
  exact travel_unique ne (travel_join (paint_path U V x) (travel_reverse endAt)) h

theorem paint_respects (ne : ¬ U.center ≃ₛ V.center) : Respects (paint U V) := by
  intro p q he
  have h := paint_difference ne (.done he)
  revert h
  cases paint U V p <;> cases paint U V q <;> decide

theorem realize_lanes (ne : ¬ U.center ≃ₛ V.center) :
    ∃ f : Reader, Respects f ∧
      (∀ x, bit f U.center x = U.charge x) ∧ (∀ x, bit f V.center x = V.charge x) :=
  ⟨paint U V, paint_respects ne,
    fun x => paint_difference ne (travel_one (.inl (step_input U x))),
    fun x => paint_difference ne (travel_one (.inr (step_input V x)))⟩

theorem valid_of_allows {F : I → Term → Bool} (h : Allows A F) :
    ∀ i, ValidRow (F i) := by
  obtain ⟨f, hf, data⟩ := h
  intro i
  constructor
  · intro x y e
    rw [data, data, bit_same hf (.refl _) e]
  · intro x e
    rw [data, bit_trivial hf e]

theorem two_realize (ha : Separate A) {i j : I} (ij : i ≠ j)
    (cover : ∀ k, k = i ∨ k = j) {F : I → Term → Bool} (ok : ∀ k, ValidRow (F k)) :
    Allows A F := by
  let U : Lane := ⟨A i, F i, ok i⟩
  let V : Lane := ⟨A j, F j, ok j⟩
  have ne : ¬ U.center ≃ₛ V.center := fun e => ij (ha i j e)
  obtain ⟨f, hf, lu, lv⟩ := realize_lanes ne
  refine ⟨f, hf, fun t x => ?_⟩
  rcases cover t with rfl|rfl
  · exact (lu x).symm
  · exact (lv x).symm

theorem small_patterns (ha : Separate A) (small : ¬ AtLeastThree I) (F : I → Term → Bool) :
    Allows A F ↔ ∀ i, ValidRow (F i) := by
  refine ⟨valid_of_allows, fun ok => ?_⟩
  by_cases twoNames : ∃ i j : I, i ≠ j
  · obtain ⟨i, j, ij⟩ := twoNames
    apply two_realize ha ij _ ok
    intro k
    by_cases ki : k = i
    · exact .inl ki
    · exact .inr (Classical.byContradiction (fun kj => small ⟨k, i, j, ki, kj, ij⟩))
  by_cases any : Nonempty I
  · obtain ⟨i⟩ := any
    let U : Lane := ⟨A i, F i, ok i⟩
    let V : Lane := ⟨a ◇ A i, F i, ok i⟩
    have ne : ¬ U.center ≃ₛ V.center := fun e =>
      distinct_letters.2.2 (cancel (e.symm.trans (first_neutral (A i)).symm))
    obtain ⟨f, hf, lu, _⟩ := realize_lanes ne
    refine ⟨f, hf, fun t x => ?_⟩
    have eq : t = i := Classical.byContradiction (fun e => twoNames ⟨t, i, e⟩)
    rw [eq]
    exact (lu x).symm
  · exact ⟨blank, one_answer.1, fun i _ => False.elim (any ⟨i⟩)⟩

theorem small_assignment_records (ha : Separate A) (hb : Separate B) (small : ¬ AtLeastThree I) :
    SameRecords A B :=
  fun F => (small_patterns ha small F).trans (small_patterns hb small F).symm

theorem complete_boundary (ha : Separate A) (hb : Separate B) :
    SameRecords A B ↔ ¬ AtLeastThree I ∨ Aligned A B := by
  constructor
  · intro h
    by_cases slots : AtLeastThree I
    · exact .inr ((records_iff_aligned ha hb slots).mp h)
    · exact .inl slots
  · rintro (h|h)
    · exact small_assignment_records ha hb h
    · exact aligned_records h

theorem translated_gap {t : Term} (e : x ≃ₛ u ◇ t) (k : y ≃ₛ v ◇ t) :
    gap x y ≃ₛ gap u v :=
  (Eqv.pair e (mirror_congr k)).trans ((shuffle _ _ _ _).trans
    ((Eqv.pair (.refl _) (opposite t)).trans (neutral _)))

theorem aligned_unsigned (h : Aligned A B) : Unsigned A B := by
  intro i j
  rcases h with ⟨_, h⟩|⟨_, h⟩
  · exact .inl (translated_gap (h i) (h j))
  · exact .inr (translated_gap (h i) (h j))

def neighboursA : Bool → Term
  | false => c
  | true => a

def distantB : Bool → Term
  | false => c
  | true => a ◇ a

theorem sharp_pair : Separate neighboursA ∧ Separate distantB ∧
    SameRecords neighboursA distantB ∧ ¬ Aligned neighboursA distantB := by
  have ha : Separate neighboursA := by
    intro i j
    rw [normal_iff]
    cases i <;> cases j <;> decide
  have hb : Separate distantB := by
    intro i j
    rw [normal_iff]
    cases i <;> cases j <;> decide
  have small : ¬ AtLeastThree Bool := by
    rintro ⟨i, j, k, ij, ik, jk⟩
    revert ij ik jk
    cases i <;> cases j <;> cases k <;> decide
  refine ⟨ha, hb, small_assignment_records ha hb small, ?_⟩
  intro h
  have impossible := aligned_unsigned h true false
  rw [SameTest, normal_iff, normal_iff] at impossible
  revert impossible
  decide

/-- Setting every nontrivial comparison to true excludes any three-entry
    parity identity, even with repeated tokens or inputs. -/
def bright (x : Term) : Bool := decide (normal x ≠ normal c)

theorem bright_valid : ValidRow bright := by
  constructor
  · intro t z e
    have equiv : t ≃ₛ c ↔ z ≃ₛ c := by
      rcases e with h|h
      · exact ⟨fun k => h.symm.trans k, fun k => h.trans k⟩
      · constructor
        · intro k
          have r := mirror_congr (h.symm.trans k)
          rw [reverse_twice] at r
          exact r
        · exact fun k => h.trans (mirror_congr k)
    rw [normal_iff, normal_iff] at equiv
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ((not_congr equiv).trans decide_eq_true_iff.symm))
  · intro t h
    simp [bright, (normal_iff _ _).mp h]

theorem no_small_triple (ha : Separate A) (small : ¬ AtLeastThree I) (i j k : I)
    (n : Nonloops x y z) :
    ¬ Universal (A i) (A j) (A k) x y z ∧ ¬ Triangle (A i) (A j) (A k) x y z := by
  have h : ¬ Universal (A i) (A j) (A k) x y z := by
    intro law
    obtain ⟨t, ht, records⟩ :=
      (small_patterns ha small (fun _ => bright)).mpr (fun _ => bright_valid)
    change ∀ l p, bright p = bit t (A l) p at records
    have on (p : Term) (hp : ¬ p ≃ₛ c) : bright p = true :=
      decide_eq_true (fun e => hp ((normal_iff _ _).mpr e))
    have e := law t ht
    rw [parity, ← records i x, ← records j y, ← records k z,
      on x n.1, on y n.2.1, on z n.2.2] at e
    cases e
  exact ⟨h, fun triangle => h (inputs_universal (triangle_inputs triangle))⟩

end Splitting.Marks
