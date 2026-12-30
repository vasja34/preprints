import Splitting.Observers
import Splitting.Products

/-! The full table of side readings, with the same detector throughout. -/
namespace Splitting
open Term
universe u
variable {R : Type u} {q : Term → R}

def record (q : Term → R) (x z : Term) := q (x ◇ z)

theorem record_respects (hq : Respects q) : Respects (record q) :=
  fun _ _ h => funext fun z => hq _ _ (.pair h (.refl z))

theorem record_stable (hq : Respects q) : Stable (record q) := by
  intro x y z h
  funext t
  exact (hq _ _ (.assoc x z t)).trans
    ((congrFun h (z ◇ t)).trans (hq _ _ (Eqv.assoc y z t).symm))

theorem bare (hq : Respects q) (x : Term) : record q x c = q x :=
  hq _ _ (neutral x)

theorem record_iff (hq : Respects q) (x y : Term) :
    record q x = record q y ↔ SameIn q x y := by
  constructor
  · intro h d
    have e := (stable_iff _ (record_respects hq)).mp (record_stable hq) x y h d
    exact (bare hq _).symm.trans ((congrFun e c).trans (bare hq _))
  · exact fun h => funext fun z => h (.after .bare z)

theorem record_pair (hq : Respects q) {x y z t : Term}
    (h : record q x = record q y) (k : record q z = record q t) :
    record q (x ◇ z) = record q (y ◇ t) :=
  (record_stable hq _ _ _ h).trans ((record_respects hq _ _ (.swap y z)).trans
    ((record_stable hq _ _ _ k).trans (record_respects hq _ _ (.swap t y))))

theorem record_mirror (hq : Respects q) {x y : Term} (h : record q x = record q y) :
    record q (mirror x) = record q (mirror y) := by
  have h' := record_stable hq _ _ (mirror y ◇ mirror x) h.symm
  have reduce (s t : Term) : s ◇ (mirror s ◇ t) ≃ₛ t :=
    (Eqv.assoc _ _ _).symm.trans ((Eqv.pair (opposite _) (.refl _)).trans (first_neutral _))
  exact (record_respects hq _ _ (reduce y _)).symm.trans (h'.trans
    (record_respects hq _ _ ((Eqv.pair (.refl _) (.swap _ _)).trans (reduce x _))))

theorem record_act (hq : Respects q) {x y : Term}
    (h : record q x = record q y) (p : Term) : record q (act p x) = record q (act p y) := by
  induction p with
  | a => exact h
  | b => exact record_mirror hq h
  | c => rfl
  | join _ _ hu hv => exact record_pair hq hu hv

theorem record_map (hq : Respects q) {x y : Term}
    (h : record q x = record q y) {f : Term → Term} (hf : AddMap f) :
    record q (f x) = record q (f y) :=
  (record_respects hq _ _ (represent hf x)).trans
    ((record_act hq h _).trans (record_respects hq _ _ (represent hf y).symm))

theorem descends (hq : Respects q) {x y z t : Term}
    (h : record q x = record q y) (k : record q z = record q t)
    {f : Term → Term → Term} (hf : Bi f) : record q (f x z) = record q (f y t) :=
  (record_map hq h (hf.2 z)).trans (record_map hq k (hf.1 y))

theorem readings (hq : Respects q) {f g : Term → Term → Term} (hf : Bi f) (hg : Bi g) :
    (∀ x y z, q (f x y ◇ z) = q (g x y ◇ z)) ↔ record q (f a a) = record q (g a a) := by
  refine ⟨fun h => funext (h a a), fun h x y => ?_⟩
  have e : record q (f x y) = record q (g x y) :=
    (record_respects hq _ _ (classify hf x y)).trans
      ((record_map hq h (code_add (act x y))).trans (record_respects hq _ _ (classify hg x y).symm))
  exact fun z => congrFun e z

def Blind (q : Term → R) : Prop :=
  ∀ x y z, q (law a x y ◇ z) = q (law b x y ◇ z)

theorem blind_iff (hq : Respects q) : Blind q ↔ record q a = record q b :=
  readings hq (bilinear a) (bilinear b)

theorem record_cancel (hq : Respects q) (x y z : Term) :
    record q (x ◇ z) = record q (y ◇ z) ↔ record q x = record q y := by
  refine ⟨fun h => ?_, fun h => record_stable hq x y z h⟩
  exact (record_respects hq _ _ (undo_common x z)).symm.trans
    ((record_stable hq _ _ (mirror z) h).trans (record_respects hq _ _ (undo_common y z)))

def Small (f : Term → R) : Prop := ∀ x y z, f x = f y ∨ f y = f z ∨ f x = f z

theorem small_records (hq : Respects q) : Blind q ↔ Small (record q) := by
  rw [blind_iff hq]
  have h := record_respects hq
  constructor
  · intro e x y z
    have t := ceiling (record q) h (record_stable hq) e
    rcases t x with xh|xh <;> rcases t y with yh|yh <;> rcases t z with zh|zh <;>
      simp only [xh,yh,zh] <;> simp
  · intro e
    have ca : record q c = record q a ↔ record q b = record q c := by
      rw [← record_cancel hq c a b, h _ _ (first_neutral b), h _ _ Eqv.splitC.symm]
    rcases e a b c with ab|bc|ac
    · exact ab
    · exact (ca.mpr bc).symm.trans bc.symm
    · exact ac.trans (ca.mp ac.symm).symm

theorem lamp_complete (x y : Term) : record lamp x = record lamp y ↔ x ≃ₛ y := by
  refine ⟨fun h => ?_, fun h => record_respects lamp_object _ _ h⟩
  have lit : lamp (y ◇ mirror x) = true :=
    (congrFun h (mirror x)).symm.trans ((lamp_iff _).mpr (opposite x))
  exact cancel ((opposite x).trans ((lamp_iff _).mp lit).symm)

theorem lamp_mirror (x : Term) : lamp (mirror x) = lamp x := by
  have e : mirror x ≃ₛ c ↔ x ≃ₛ c := by
    refine ⟨fun h => ?_, fun h => mirror_congr h⟩
    simpa only [reverse_twice,mirror] using mirror_congr h
  exact Bool.eq_iff_iff.mpr ((lamp_iff _).trans (e.trans (lamp_iff _).symm))

theorem one_side :
    (∀ x y, lamp (law a x y) = lamp (law b x y)) ∧
    lamp (law a a a ◇ b) = true ∧ lamp (law b a a ◇ b) = false :=
  ⟨fun _ _ => (lamp_mirror _).symm,rfl,rfl⟩

theorem blind_readers : Blind blank ∧ Blind toggle :=
  ⟨fun _ _ _ => rfl, (blind_iff toggle_object).mpr
    (funext fun z => toggle_stable _ _ z rfl)⟩

end Splitting
