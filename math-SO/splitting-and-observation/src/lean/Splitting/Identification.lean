import Splitting.Alignment
import Splitting.Arbitrary

/-! Equal rows even with separately proposed detectors. -/
namespace Splitting
open Term

def Identifies (s : Term → Prop) : Prop :=
  ∀ q r : Term → Bool, Respects q → Respects r →
    (∀ v, s v → ∀ x, row q a v x = row r b v x) → (Blind q ∧ Blind r ∧ q = r)

theorem identification_iff {s : Term → Prop} {u : Term} (hu : s u) :
    Identifies s ↔ Tells s := by
  constructor
  · intro hi q hq agrees
    exact (hi q q hq hq (fun v hv x => agrees v hv x a)).1
  · intro ht q r hq hr rows
    have gen := (settings_iff hu).mp ht
    have bl := cross_detector hq hr hu gen rows
    exact ⟨bl.1,bl.2,same_detector hq hr hu gen rows⟩

theorem arbitrary_witness {s : Term → Prop} {u : Term} (hu : s u)
    (fails : ¬Tells s) :
    ∃ q : Term → Bool, Respects q ∧
    (∀ v, s v → ∀ x, row q a v x = row q b v x) ∧
    row q a (u ◇ a) a = false ∧ row q b (u ◇ a) a = true := by
  have m := indicator_iff s u
  exact ⟨indicator s u,indicator_object m,fun v h x => chosen m v h x a,
    differs m (fun hs => fails ((settings_iff hu).mpr hs))⟩

end Splitting
