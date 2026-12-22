module

public import UnaryHeights.Finite.Translation
public import UnaryHeights.Finite.Budget

@[expose] public section

/-! Work entirely at one level. Split image and preimage by adjoining
the floor and intersecting with the unit. No other shifts occur here. -/

noncomputable section
namespace HeightTest.Level
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions

set_option maxHeartbeats 900000
variable {i : Type} [Fintype i] {n : ℕ} {x : Word i}

theorem interval (h : Common n x) (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    (place A p).scale n ((place A p).o.pow i) ≤ x.run A p ∧
    x.run A p ≤ (place A p).o.pow i := by
  obtain ⟨e,r⟩ := to_formula h
  rw [← r A p]
  exact ⟨above _ _ _ _, below _ _ _ _⟩

theorem range {u : Unary} (h : Common n u) (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    -(n : ℝ) ≤ u.height A p ∧ u.height A p ≤ 0 := by
  let T := place A p
  have z := T.pow_mem Unit
  have e : T.toLatticeSystem.logIndex (T.o.pow Unit) = 0 := sub_self _
  obtain ⟨l,r⟩ := interval h A p
  have a := SubalgebraIsFractionRingCondition.integral_identity_bound (u.lat A p)
    (h_s_tendsto_mem n z) l
  have b := SubalgebraIsFractionRingCondition.integral_identity_bound z (u.lat A p) r
  rw [integral_identity_identity_range_gt_rel _ z, e, Fintype.card_unit, Nat.cast_one,
    mul_one, zero_sub] at a
  exact ⟨a, b.trans_eq e⟩

theorem width_le (h : Common n x) : x.width ≤ n := by
  induction h with
  | top => exact Nat.cast_nonneg _
  | bot => simp [Word.width]
  | name => exact le_rfl
  | cut _ _ _ h k | add _ _ _ h k => exact max_le h k

section
variable [DecidableEq i] {d : ℕ}

def last (n : ℕ) (c : Coordinate i (Fin d)) (x : Word i) : Unary :=
  .add c.projectLast x (.move n (.base Unit))

def rest (c : Coordinate i (Fin d)) (x : Word i) : Word (Fin d) :=
  .cut c.includeRest (.base (Fin d)) x

theorem split (h : Common n x) (c : Coordinate i (Fin d)) (A : ArithmeticGaussianGeometry)
    (p : Nat.Primes) :
    (last n c x).height A p + (rest c x).height A p = x.height A p := by
  let T := place A p
  obtain ⟨l,r⟩ := interval h A p
  have a : (last n c x).run A p = (x.run A p).map c.projectLast := by
    simp only [last, Word.run, Rat.cast_natCast]
    have u := mono_identity c.projectLast ((integral_image T c.includeLast n).trans l)
    rw [h_identity, c.last, matrix_eq_s] at u
    exact sup_eq_left.mpr u
  have b : (rest c x).run A p = (x.run A p).comap c.includeRest := by
    have w := integral_image T c.projectRest 0
    rw [s_identity h_ss_identity_mem, s_identity h_ss_identity_mem] at w
    have u := comap_submodule_iff.mp ((mono_identity c.projectRest r).trans w)
    have v := monotone_setoid c.includeRest u
    rw [comap_eq_v, c.rest, comap_one] at v
    exact inf_eq_right.mpr v
  unfold Word.height
  rw [a,b,add_comm]
  exact (T.integral_identity_eq_deg _ _ _ _ c.rest c.last
    c.decomposition c.orthogonal (x.lat A p)).symm
end

def slices (n : ℕ) : (d : ℕ) → {j : Type} → [Fintype j] → [DecidableEq j] →
    (j ≃ Fin d) → Word j → List Unary
  | 0, _, _, _, _, _ => []
  | d+1, _, _, _, e, x =>
    let c := lastSplit e
    last n c x :: slices n d (Equiv.refl (Fin d)) (rest c x)

theorem split_list (h : Common n x) (d : ℕ) [DecidableEq i] (e : i ≃ Fin d) :
    (slices n d e x).length = d ∧ (∀ u ∈ slices n d e x, Common n u) ∧
    ∀ A p, heightSum A p (slices n d e x) = x.height A p := by
  induction d generalizing i with
  | zero =>
    let _ : IsEmpty i := Function.isEmpty e
    simp [slices, Word.empty]
  | succ d ih =>
    let c := lastSplit e
    have l : Common n (last n c x) := .add _ h (.bot _)
    have r : Common n (rest c x) := .cut _ (.top _) h
    obtain ⟨a,b,g⟩ := ih r (Equiv.refl (Fin d))
    rw [slices]
    refine ⟨congrArg Nat.succ a, ?_, ?_⟩
    · intro u m
      rcases List.mem_cons.mp m with rfl|m
      · exact l
      · exact b _ m
    · intro A p
      rw [total_cons, g]
      exact split h c A p

def narrow (n : ℕ) (x : Word i) : List Unary := by
  classical
  exact slices n (Fintype.card i) (Fintype.equivFin i) x

theorem narrow_spec (h : Common n x) :
    (narrow n x).length = Fintype.card i ∧ (∀ u ∈ narrow n x, Common n u) ∧
    ∀ A p, heightSum A p (narrow n x) = x.height A p := by
  classical
  exact split_list h _ _

end HeightTest.Level
