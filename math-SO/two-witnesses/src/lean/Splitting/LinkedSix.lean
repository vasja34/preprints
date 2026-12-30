import Splitting.Fork
import Splitting.Orbit
namespace Splitting.Actions.Witness

def asOrbit (A : SixMatrix) : Orbit.Matrix := ⟨A.x,A.y,A.z,A.w⟩
def ofOrbit (A : Orbit.Matrix) : SixMatrix := ⟨A.xx,A.xy,A.yx,A.yy⟩

theorem six_orbit (s : Int) (A : SixMatrix) :
    SixAllowed s A ↔ Orbit.Allowed s (asOrbit A) := Iff.rfl

theorem one_input (s : Int) (hs : s ∣ 6) (A : SixMatrix) (v : Int × Int) :
    ∃ B, SixAllowed s B ∧ sixAct B v = sixAct A v := by
  obtain ⟨B,h,e⟩ := Orbit.orbit_divisor hs (asOrbit A) v.1 v.2
  exact ⟨ofOrbit B,h,e⟩

theorem no_uniform_replacement :
    ¬ ∃ B, SixAllowed 6 B ∧ ∀ v, sixAct B v = sixAct sixJ v := by
  rintro ⟨B,h,e⟩
  have eq := (six_action_faithful ..).mp e
  subst B
  exact (by decide : ¬ (6 : Int) ∣ 0-0-3*1) ((six_allowed_iff ..).mp h).2

theorem no_square_three (x : Int) (e : x*x = 3) : False := by
  obtain ⟨y,hy⟩ := fork_divisible_square x ⟨1,by omega⟩
  have : 3 = 9 * (y*y) := by rw [← e,hy];grind
  omega

theorem commuting_impossible (A B : SixMatrix) (q : SixQuarter A) (u : SixPhiThree B) :
    sixMul A B ≠ sixMul B A := by
  intro ab
  have q' := (six_quarter_iff A).mp q
  have u' := (six_phi_three_iff B).mp u
  let W := forkLinear 2 1 B sixId
  have ha : ForkSquare 1 A := by
    simp only [ForkSquare,sixPoly,sixMul,sixZero,SixMatrix.mk.injEq] at q' ⊢
    grind
  have hw : ForkSquare 3 W := by
    simp only [W,ForkSquare,sixPoly,sixMul,sixZero,sixId,forkLinear,SixMatrix.mk.injEq] at u' ⊢
    grind
  have aw : sixMul A W = sixMul W A := by
    simp only [W,sixMul,sixId,forkLinear,SixMatrix.mk.injEq] at ab ⊢
    grind
  have ta := (fork_square_trace 1 (by decide) A ha).1
  have tw := (fork_square_trace 3 (by decide) W hw).1
  have sq : sixMul (sixMul A W) (sixMul A W) = forkScalar 3 := by
    have assoc (X Y Z : SixMatrix) : sixMul (sixMul X Y) Z = sixMul X (sixMul Y Z) := by
      simp only [sixMul,SixMatrix.mk.injEq];grind
    unfold ForkSquare at ha hw
    rw [assoc,← assoc W,← aw,assoc A W W,hw,← assoc,ha]
    rfl
  have diag : sixMul A W = forkScalar (A.x*W.x+A.y*W.z) := by
    simp only [sixMul,forkScalar,SixMatrix.mk.injEq] at aw ⊢
    grind
  rw [diag] at sq
  apply no_square_three (A.x*W.x+A.y*W.z)
  simpa [sixMul,forkScalar] using congrArg SixMatrix.x sq

theorem linked_answers :
    (∀ s : Int, s ∣ 6 → ∀ A v, ∃ B, SixAllowed s B ∧ sixAct B v = sixAct A v) ∧
    (SixQ 1 ∧ SixU 1) ∧ (¬ SixQ 2 ∧ SixU 2) ∧
    (SixQ 3 ∧ ¬ SixU 3) ∧ (¬ SixQ 6 ∧ ¬ SixU 6) :=
  ⟨one_input,six_four_answers⟩
end Splitting.Actions.Witness
