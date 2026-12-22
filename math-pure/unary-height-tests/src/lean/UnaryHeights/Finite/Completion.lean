module

public import UnaryHeights.Finite.IntegerClosure

@[expose] public section

/-! The exact recognition target at a single prime. -/

noncomputable section
namespace HeightTest.FirstDepth
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison Filter Topology
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory

variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i j : Type} [Fintype i] [Fintype j]
  {X X' : (place A p).Sub i} {Y Y' : (place B p).Sub i}

variable {U U' : Window A p i} {V V' : Window B p i}

theorem index (e : Agree A B p) (h : Relates A B p U.val V.val)
    (k : Relates A B p U'.val V'.val) :
    (place A p).rel U.val U'.val = (place B p).rel V.val V'.val := by
  rw [StrictSupLeSupRightTheory.rel_identity_shift_add_bot_mem U.property.1 U'.property.1,
      StrictSupLeSupRightTheory.rel_identity_shift_add_bot_mem V.property.1 V'.property.1]
  exact iSup_congr fun n => (h n).rel e (k n)

theorem order (e : Agree A B p) (h : Relates A B p U.val V.val)
    (k : Relates A B p U'.val V'.val) : U ≤ U' ↔ V ≤ V' :=
  ⟨fun a => (place B p).strict ((index e h k).symm.trans ((place A p).rel_eq_zero_of_le a)),
   fun a => (place A p).strict ((index e h k).trans ((place B p).rel_eq_zero_of_le a))⟩

theorem single_partner (e : Agree A B p) (h : Relates A B p U.val V.val)
    (k : Relates A B p U.val V'.val) : V = V' :=
  le_antisymm ((order e h k).mp le_rfl) ((order e k h).mp le_rfl)

def send (e : Agree A B p) (U : Window A p i) : Window B p i := (other e U).choose

theorem graph (e : Agree A B p) (U : Window A p i) :
    Relates A B p U.val (send e U).val := (other e U).choose_spec

theorem back (e : Agree A B p) (U : Window A p i) : send e.flip (send e U) = U :=
  single_partner e.flip (graph e.flip (send e U)) (fun n => (graph e U n).flip)

def iso (e : Agree A B p) (i : Type) [Fintype i] : Window A p i ≃o Window B p i where
  toFun := send e
  invFun := send e.flip
  left_inv := back e
  right_inv := back e.flip
  map_rel_iff' := (order e (graph e _) (graph e _)).symm

structure Extends (f : Window A p i ≃o Window B p i) : Prop where
  on_words : ∀ x : Script i, f (node A p x) = node B p x
  measured : ∀ X Y, (place B p).rel (f X).val (f Y).val = (place A p).rel X.val Y.val

theorem laws (e : Agree A B p) (i : Type) [Fintype i] : Extends (iso e i) where
  on_words x := single_partner e (graph e (node A p x))
    (fun n => (Joint.script A B p x).thicken n)
  measured X Y := (index e (graph e X) (graph e Y)).symm

/-- A point is determined by its directed costs to finite words.
The probing sequence approaches the second object's thickening at each depth. -/
theorem detected {S T : Window B p i}
    (h : ∀ x : Script i, (place B p).rel S.val (valAt B p x) =
      (place B p).rel T.val (valAt B p x)) : S ≤ T := by
  apply s_bound S.property.1 T.property.1
  intro n
  obtain ⟨u,d⟩ := T.property.2 n
  have c := EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_rel (tendsto_const_nhds (x := S.val)) d
  have g := EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_rel (tendsto_const_nhds (x := T.val)) d
  exact (place B p).strict ((tendsto_nhds_unique c (g.congr (fun k => (h (u k)).symm))).trans
    ((place B p).rel_eq_zero_of_le le_sup_left))

theorem unique {f g : Window A p i ≃o Window B p i} (h : Extends f) (k : Extends g) :
    f = g := by
  have d (U : Window A p i) (x : Script i) : (place B p).rel (f U).val (valAt B p x) =
      (place B p).rel (g U).val (valAt B p x) := by
    have r := (h.measured U (node A p x)).trans (k.measured U (node A p x)).symm
    rw [h.on_words, k.on_words] at r
    exact r
  exact OrderIso.ext <| funext fun U => le_antisymm (detected (d U)) (detected (fun x => (d U x).symm))

theorem recognition :
    Positive A B p ↔ ∀ i [Fintype i], ∃! f : Window A p i ≃o Window B p i, Extends f := by
  rw [exactly]
  constructor
  · intro e k _
    exact ⟨iso e k, laws e k, fun _ h => unique h (laws e k)⟩
  · intro t k _ x hx
    obtain ⟨f,h,-⟩ := t k
    let a : Script k := ⟨x,hx⟩
    let b : Script k := ⟨.base k,.base k⟩
    have d := h.measured (node A p a) (node A p b)
    have r := h.measured (node A p b) (node A p a)
    rw [h.on_words,h.on_words] at d r
    exact congrArg₂ (· - ·) (congrArg ENNReal.toReal d.symm) (congrArg ENNReal.toReal r.symm)

theorem related {f : Window A p i ≃o Window B p i} (e : Agree A B p) (h : Extends f)
    (U : Window A p i) : Relates A B p U.val (f U).val := by
  rw [unique h (laws e i)]
  exact graph e U

end HeightTest.FirstDepth
