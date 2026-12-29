import Splitting.Alignment

namespace Splitting
open Term
universe u

theorem stable_single {R : Type u} {q : Term → R} (hq : Respects q) (hs : Stable q)
    (u : Term) : Like q u ↔ Blind q := by
  refine ⟨?_,fun h x y => h x y u⟩
  intro same x y z
  have undo := hs _ _ (mirror u) (same x y)
  have basic := (hq _ _ (undo_common _ u)).symm.trans (undo.trans (hq _ _ (undo_common _ u)))
  exact hs _ _ z basic

theorem restricted_pairs (u v : Term) :
    ∀ q : Term → Bool, Respects q → Stable q → Like q u → Like q v → Blind q :=
  fun _ hq hs e _ => (stable_single hq hs _).mp e

theorem restrict_changes :
    (∀ q : Term → Bool, Respects q → Stable q → Like q c → Like q c → Blind q) ∧
    ¬ Tells (PairOf c c) :=
  ⟨restricted_pairs c c,one_never c⟩

theorem start_anywhere (x : Term) (s : Form) :
    feed x s = feed (showForm s) (normal x) := by
  have e := feed_swap x (showForm s) Form.mid
  change feed (showForm s) (normal x) = feed x (normal (showForm s)) at e
  rw [normal_show] at e
  exact e.symm

theorem hole_side (h : Hole) (x : Term) : plug h x ≃ₛ x ◇ plug h c := by
  induction h with
  | bare => exact (neutral x).symm
  | after _ z ih => exact (Eqv.pair ih (.refl z)).trans (.assoc _ _ _)
  | before z _ ih =>
    exact (Eqv.swap _ _).trans ((Eqv.pair ih (.refl z)).trans
      ((Eqv.assoc _ _ _).trans (.pair (.refl _) (.swap _ _))))

theorem largest_stable {U : Type u} (q : Term → U) (s : Term → Term → Prop)
    (sub : ∀ x y, s x y → q x = q y)
    (adj : ∀ x y z, s x y → s (x ◇ z) (y ◇ z)) {x y : Term} (h : s x y) :
    record q x = record q y :=
  funext fun z => sub _ _ (adj _ _ z h)

theorem spans_all {s : Term → Prop} {u : Term} (gen : Span s u a) (x : Term) :
    Span s u x := by
  induction x with
  | a => exact gen
  | b => exact .reverse gen
  | c => exact .base
  | join _ _ ih jh => exact .combine ih jh

end Splitting
