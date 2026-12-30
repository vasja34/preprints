import Splitting.Device

namespace Splitting.Panels
open Splitting Splitting.Term Splitting.Marks

variable {d e u v w x y z : Term} {q : Reader}
variable {I : Type} {A B : I → Term} {F : I → Term → Bool}

/-- A fibre is the image of the instruction d followed by adjoining u. -/
def InFibre (d u v : Term) : Prop := ∃ x, embedAt d u x ≃ₛ v

theorem fibre_refl (d u : Term) : InFibre d u u :=
  ⟨c, (Eqv.pair (act_neutral d) (.refl u)).trans (first_neutral u)⟩

theorem fibre_congr (d : Term) (h : u ≃ₛ v) : InFibre d u v := by
  obtain ⟨t, k⟩ := fibre_refl d u
  exact ⟨t, k.trans h⟩

theorem fibre_symm (h : InFibre d u v) : InFibre d v u := by
  obtain ⟨p, hp⟩ := h
  refine ⟨mirror p, ?_⟩
  exact (Eqv.pair (must_reverse (lawful d) p) hp.symm).trans
    ((Eqv.swap _ _).trans ((Eqv.pair (.swap _ _) (.refl _)).trans (undo_common _ _)))

theorem fibre_trans (k : InFibre d u v) (h : InFibre d v w) : InFibre d u w := by
  obtain ⟨p, hp⟩ := k
  obtain ⟨r, hr⟩ := h
  exact ⟨r ◇ p, (image_input d u p r).trans ((Eqv.pair (.refl _) hp).trans hr)⟩

theorem fibre_eq (h : InFibre d u v) : InFibre d u = InFibre d v := by
  funext p
  exact propext ⟨fibre_trans (fibre_symm h), fibre_trans h⟩

theorem fibre_intersect (hu : InFibre d u w) (hv : InFibre d v w) :
    InFibre d u = InFibre d v :=
  (fibre_eq hu).trans (fibre_eq hv).symm

/-- A single reader for all rows and all inputs. -/
def Panel (d : Term) (A : I → Term) (F : I → Term → Bool) : Prop :=
  ∃ f : Reader, Respects f ∧ ∀ i x, F i x = deviceBit f d (A i) x

def PanelEq (d : Term) (A : I → Term) (e : Term) (B : I → Term) : Prop :=
  ∀ F, Panel d A F ↔ Panel e B F

theorem panel_row_valid (h : Panel d A F) (i : I) : ValidRow (F i) := by
  obtain ⟨f, hf, eq⟩ := h
  constructor
  · intro p t k
    rw [eq, eq]
    exact device_input hf d (.refl _) k
  · intro p hp
    rw [eq]
    exact device_neutral hf _ _ hp

/-- Local names are actual expressions, with no numerical decoding. -/
def Chart (d u : Term) (A L : I → Term) : Prop :=
  ∀ i, embedAt d u (L i) ≃ₛ A i

theorem chart_exists (h : ∀ i, InFibre d u (A i)) :
    ∃ L, Chart d u A L :=
  ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

theorem chart_separate {L : I → Term} (ha : Separate A) (h : Chart d u A L) :
    Separate L := by
  intro i j k
  exact ha _ _ ((h i).symm.trans ((Eqv.pair (change_data d k) (.refl u)).trans (h j)))

theorem chart_unique {L M : I → Term} (hd : ¬ d ≃ₛ c)
    (h : Chart d u A L) (k : Chart d u A M) (i : I) : L i ≃ₛ M i :=
  (embed_faithful hd _ _ _).mp ((h i).trans (k i).symm)

theorem chart_panel {L : I → Term} (hd : ¬ d ≃ₛ c) (h : Chart d u A L) :
    Panel d A F ↔ Allows L F := by
  constructor
  · rintro ⟨f, hf, data⟩
    refine ⟨pullReader d u f, pull_ok _ _ hf, fun i t => ?_⟩
    exact (data i t).trans (transferred_bit hf (.inl (.refl d)) (h i) t).symm
  · rintro ⟨f, hf, data⟩
    refine ⟨liftReader d u f, lift_ok _ _ _, fun i t => ?_⟩
    have k := transferred_bit (lift_ok d u f) (.inl (.refl d)) (h i) t
    rw [recover_reader hd hf] at k
    exact (data i t).trans k

/-- The tags in this fibre. Different representatives of the same fibre
    give the same membership predicate by fibre_eq. -/
abbrev Region (d : Term) (A : I → Term) (u : Term) :=
  { i : I // InFibre d u (A i) }

def Restricted (d : Term) (A : I → Term) (F : I → Term → Bool) (u : Term) : Prop :=
  Panel d (fun i : Region d A u => A i.val) (fun i => F i.val)

theorem restrict_panel (h : Panel d A F) (u : Term) : Restricted d A F u := by
  obtain ⟨f, hf, data⟩ := h
  exact ⟨f, hf, fun i => data i.val⟩

/-- Choose by the whole membership predicate, never by an arbitrary spelling
    of its origin. Each endpoint of a row lies in its setting's fibre. -/
theorem glue_panels (localData : ∀ u, Restricted d A F u) : Panel d A F := by
  let fits (S : Term → Prop) (f : Reader) : Prop :=
    Respects f ∧ ∀ i, S (A i) → ∀ t, F i t = deviceBit f d (A i) t
  let pick (S : Term → Prop) : Reader := @Classical.epsilon Reader ⟨blank⟩ (fits S)
  have picked (w : Term) : fits (InFibre d w) (pick (InFibre d w)) := by
    apply @Classical.epsilon_spec Reader (fits (InFibre d w))
    obtain ⟨f, hf, data⟩ := localData w
    exact ⟨f, hf, fun i hi => data ⟨i, hi⟩⟩
  let g : Reader := fun t => pick (InFibre d t) t
  have hg : Respects g := by
    intro p t h
    change pick (InFibre d p) p = pick (InFibre d t) t
    rw [fibre_eq (fibre_congr d h)]
    exact (picked t).1 p t h
  have here (w p : Term) (h : InFibre d w p) : g p = pick (InFibre d w) p :=
    congrArg (fun S => pick S p) (fibre_eq h).symm
  refine ⟨g, hg, fun i t => ?_⟩
  have right : InFibre d (A i) (mirror (act d t) ◇ A i) :=
    ⟨mirror t, .pair (must_reverse (lawful d) t) (.refl _)⟩
  have left : InFibre d (A i) (act d t ◇ A i) := ⟨t, .refl _⟩
  rw [(picked (A i)).2 i (fibre_refl d _) t, device_bit (picked (A i)).1,
    device_bit hg, bit, bit, here _ _ left, here _ _ right]

theorem split_panels (d : Term) (A : I → Term) (F : I → Term → Bool) :
    Panel d A F ↔ ∀ u, Restricted d A F u :=
  ⟨restrict_panel, glue_panels⟩

/-- Each local test is the unrestricted comparison problem at the local
    names. No consistency across distinct fibres is needed. -/
theorem fibre_factorization (hd : ¬ d ≃ₛ c) (A : I → Term) (F : I → Term → Bool) :
    Panel d A F ↔ ∀ u, ∀ L : Region d A u → Term,
      Chart d u (fun i => A i.val) L → Allows L (fun i => F i.val) := by
  constructor
  · intro data u L chart
    exact (chart_panel hd chart).mp (restrict_panel data u)
  · intro data
    apply glue_panels
    intro u
    obtain ⟨L, chart⟩ := chart_exists (d := d) (u := u)
      (A := fun i : Region d A u => A i.val) (fun i => i.property)
    exact (chart_panel hd chart).mpr (data u L chart)

/- Three-entry laws are stated on the observed input, before substitution. -/
def Rule (d u v w x y z : Term) : Prop :=
  ∀ f : Reader, Respects f →
    xor (xor (deviceBit f d u x) (deviceBit f d v y)) (deviceBit f d w z) = false

def SameRules (d : Term) (A : I → Term) (e : Term) (B : I → Term) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x y z, Nonloops x y z →
    (Rule d (A i) (A j) (A k) x y z ↔ Rule e (B i) (B j) (B k) x y z)

theorem rule_act :
    Rule d u v w x y z ↔ Universal u v w (act d x) (act d y) (act d z) := by
  unfold Rule Universal parity
  refine forall_congr' (fun f => forall_congr' (fun hf => ?_))
  rw [device_bit hf, device_bit hf, device_bit hf]

theorem chart_rule {p r s t : Term} (hd : ¬ d ≃ₛ c)
    (hu : embedAt d p r ≃ₛ u) (hv : embedAt d p s ≃ₛ v) (hw : embedAt d p t ≃ₛ w) :
    Rule d u v w x y z ↔ Universal r s t x y z := by
  constructor
  · intro law f hf
    have hg := lift_ok d p f
    have out := law _ hg
    rw [← transferred_bit hg (.inl (.refl d)) hu, ← transferred_bit hg (.inl (.refl d)) hv,
        ← transferred_bit hg (.inl (.refl d)) hw, recover_reader hd hf] at out
    exact out
  · intro law f hf
    have out := law _ (pull_ok d p hf)
    rw [parity, transferred_bit hf (.inl (.refl d)) hu, transferred_bit hf (.inl (.refl d)) hv,
        transferred_bit hf (.inl (.refl d)) hw] at out
    exact out

theorem act_nonzero (hd : ¬ d ≃ₛ c) (hx : ¬ x ≃ₛ c) : ¬ act d x ≃ₛ c :=
  fun bad => hx ((faithful d hd x c).mp (bad.trans (act_neutral d).symm))

/-- The law forces the first two settings to be in the same fibre, using
    only the corresponding pair difference. -/
theorem rule_fibre (hd : ¬ d ≃ₛ c) (hs : Three u v w) (n : Nonloops x y z)
    (law : Rule d u v w x y z) : InFibre d u v := by
  have non : Nonloops (act d x) (act d y) (act d z) :=
    ⟨act_nonzero hd n.1, act_nonzero hd n.2.1, act_nonzero hd n.2.2⟩
  have hit := ((inputs_iff hs non).mp (rule_act.mp law)).2.2
  rcases advance_sign hit with h|h
  · exact ⟨z, (Eqv.swap _ _).trans h.symm⟩
  · exact ⟨mirror z, (Eqv.pair (must_reverse (lawful d) z) (.refl u)).trans
      ((Eqv.swap _ _).trans h.symm)⟩

theorem rule_transfer (h : ∀ F : I → Term → Bool, Panel d A F → Panel e B F)
    (i j k : I) (law : Rule e (B i) (B j) (B k) x y z) :
    Rule d (A i) (A j) (A k) x y z := by
  intro f hf
  obtain ⟨g, hg, eq⟩ := h (fun l t => deviceBit f d (A l) t) ⟨f, hf, fun _ _ => rfl⟩
  change ∀ l t, deviceBit f d (A l) t = deviceBit g e (B l) t at eq
  rw [eq, eq, eq]
  exact law g hg

theorem panel_rules (h : PanelEq d A e B) : SameRules d A e B := by
  intro i j k _ _ _ _ _ _ _
  exact ⟨rule_transfer (fun F => (h F).mpr) i j k,
    rule_transfer (fun F => (h F).mp) i j k⟩

theorem rules_swap (h : SameRules d A e B) : SameRules e B d A :=
  fun i j k ij ik jk x y z n => (h i j k ij ik jk x y z n).symm

theorem rules_subpanel {J : Type} (h : SameRules d A e B)
    {t : J → I} (inj : ∀ i j, t i = t j → i = j) :
    SameRules d (fun i => A (t i)) e (fun i => B (t i)) := by
  intro i j k ij ik jk
  exact h _ _ _ (fun bad => ij (inj i j bad)) (fun bad => ik (inj i k bad))
    (fun bad => jk (inj j k bad))

theorem separate_subpanel {J : Type} (ha : Separate A)
    {t : J → I} (inj : ∀ i j, t i = t j → i = j) :
    Separate (fun i => A (t i)) :=
  fun i j h => inj i j (ha _ _ h)

/-- On any three or more tags lying in one target fibre, the source must
    have one common fibre as well. The other source tags are unrestricted. -/
theorem large_fibre {L : I → Term} (hd : ¬ d ≃ₛ c) (he : ¬ e ≃ₛ c)
    (ha : Separate A) (hb : Separate B) (h : SameRules d A e B)
    (tgt : Chart e v B L) (slots : AtLeastThree I) (i j : I) :
    InFibre d (A i) (A j) := by
  letI : DecidableEq I := fun i j => decidable_of_iff _ (decide_token ha i j)
  by_cases ij : i = j
  · subst j
    exact fibre_refl _ _
  obtain ⟨k, ki, kj⟩ := third_slot ha slots i j
  have distinct := three_slots (chart_separate hb tgt) ij (Ne.symm ki) (Ne.symm kj)
  have n := gap_nonloops distinct
  have law := (chart_rule he (tgt i) (tgt j) (tgt k)).mpr (gap_test _ _ _)
  have observed := (h i j k ij (Ne.symm ki) (Ne.symm kj) _ _ _ n).mpr law
  exact rule_fibre hd (three_slots ha ij (Ne.symm ki) (Ne.symm kj)) n observed

theorem laws_on_charts {L M : I → Term} (hd : ¬ d ≃ₛ c) (he : ¬ e ≃ₛ c)
    (h : SameRules d A e B) (src : Chart d u A L) (tgt : Chart e v B M) :
    SameLaws L M := by
  intro i j k ij ik jk p r s n
  rw [← chart_rule hd (src i) (src j) (src k),
      ← chart_rule he (tgt i) (tgt j) (tgt k)]
  exact h i j k ij ik jk p r s n

theorem aligned_on_charts {L M : I → Term} (hd : ¬ d ≃ₛ c) (he : ¬ e ≃ₛ c)
    (ha : Separate A) (hb : Separate B) (h : SameRules d A e B)
    (src : Chart d u A L) (tgt : Chart e v B M) (slots : AtLeastThree I) :
    Aligned L M :=
  (laws_iff_aligned (chart_separate ha src) (chart_separate hb tgt) slots).mp
    (laws_on_charts hd he h src tgt)

/-- With at most two slots in this target fibre, validity of the individual
    rows is enough, even if their source settings lie in different fibres. -/
theorem send_to_fibre (hd : ¬ d ≃ₛ c) (he : ¬ e ≃ₛ c)
    (ha : Separate A) (hb : Separate B) (h : SameRules d A e B)
    (tgt : ∀ i, InFibre e v (B i)) (data : Panel d A F) :
    Panel e B F := by
  obtain ⟨M, hm⟩ := chart_exists tgt
  apply (chart_panel he hm).mpr
  by_cases slots : AtLeastThree I
  · obtain ⟨i, more⟩ := slots
    have slots : AtLeastThree I := ⟨i, more⟩
    have same := large_fibre hd he ha hb h hm
    have all : ∀ j, InFibre d (A i) (A j) :=
      fun j => same slots i j
    obtain ⟨L, hl⟩ := chart_exists all
    have align := aligned_on_charts hd he ha hb h hl hm slots
    exact (aligned_records align F).mp ((chart_panel hd hl).mp data)
  · exact (small_patterns (chart_separate hb hm) slots F).mpr (panel_row_valid data)

theorem rules_suffice (hd : ¬ d ≃ₛ c) (he : ¬ e ≃ₛ c)
    (ha : Separate A) (hb : Separate B) (h : SameRules d A e B)
    (data : Panel d A F) : Panel e B F := by
  apply glue_panels
  intro p
  have inj : ∀ i j : Region e B p, i.val = j.val → i = j :=
    fun _ _ k => Subtype.ext k
  obtain ⟨f, hf, rows⟩ := data
  exact send_to_fibre hd he (separate_subpanel ha inj) (separate_subpanel hb inj)
    (rules_subpanel h inj) (v := p) (fun i => i.property)
    ⟨f, hf, fun i => rows i.val⟩

/-- Classification for arbitrary stable tags on the fixed three-trade sheet.
    The two nonneutral coefficients are independent. -/
theorem panel_iff_rules (hd : ¬ d ≃ₛ c) (he : ¬ e ≃ₛ c)
    (ha : Separate A) (hb : Separate B) :
    PanelEq d A e B ↔ SameRules d A e B :=
  ⟨panel_rules, fun h _ => ⟨rules_suffice hd he ha hb h,
    rules_suffice he hd hb ha (rules_swap h)⟩⟩

end Splitting.Panels
