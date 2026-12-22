module

public import UnaryHeights.Finite.Images
public import UnaryHeights.Finite.Budget

@[expose] public section

/-! Integral internal displacements, including both signs. -/

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open IntegralRealization RankComparison MarkedSystem.LocalCore Matrix
open scoped ENNReal

variable {i j : Type} [Fintype i] [Fintype j]

/-- This restriction concerns displacements. Labels and rational subspaces are unrestricted. -/
inductive Whole : {i : Type} → [Fintype i] → Word i → Prop
  | base (i : Type) [Fintype i] : Whole (.base i)
  | seed {i : Type} [Fintype i] (n : ℕ) (e : Form i) : Whole (.seed n e)
  | move {i : Type} [Fintype i] (z : ℤ) {x : Word i} : Whole x → Whole (.move z x)
  | add {i j : Type} [Fintype i] [Fintype j] (t : Matrix j i ℤ) {x : Word i} {y : Word j} :
      Whole x → Whole y → Whole (.add t x y)
  | cut {i j : Type} [Fintype i] [Fintype j] (t : Matrix j i ℤ) {x : Word i} {y : Word j} :
      Whole x → Whole y → Whole (.cut t x y)

namespace Whole

variable {x : Word i}

theorem integer_width (h : Whole x) : ∃ z : ℤ, x.width = z := by
  induction h with
  | base => exact ⟨0, by rw [Word.width, Int.cast_zero]⟩
  | seed n => exact ⟨n, by rw [Word.width, Int.cast_natCast]⟩
  | move z _ a =>
    obtain ⟨m, e⟩ := a
    exact ⟨m + |z|, by rw [Word.width, e, Int.cast_add, Int.cast_abs]⟩
  | add _ _ _ a b | cut _ _ _ a b =>
    obtain ⟨m, e⟩ := a
    obtain ⟨n, f⟩ := b
    rw [Word.width, e, f]
    rcases le_total (m : ℚ) n with l | l
    · exact ⟨n, max_eq_right l⟩
    · exact ⟨m, max_eq_left l⟩

theorem peel_all (h : Whole x) (d : ℕ) [DecidableEq i] (e : i ≃ Fin d) :
    ∀ u ∈ peel d e x, Whole u := by
  induction d generalizing i with
  | zero => simp [peel]
  | succ d ih =>
    obtain ⟨m, g⟩ := h.integer_width
    intro u a
    rw [peel] at a
    rcases List.mem_cons.mp a with rfl | b
    · rw [Word.lastWord, g]
      exact .add _ h (.move _ (.base _))
    · refine ih (x := Word.restWord (lastSplit e) x) ?_ _ _ b
      rw [Word.restWord, g, ← Int.cast_neg]
      exact .cut _ (.move _ (.base _)) h

theorem flag_all (h : Whole x) : ∀ u ∈ flag x, Whole u := by
  classical
  exact h.peel_all _ _

theorem seed_all (n : ℕ) (e : Form i) : ∀ u ∈ seedPartners n e, Whole u := by
  induction e with
  | gen | bot => simp [seedPartners]
  | inf _ _ a b | sup _ _ a b =>
    intro u m
    simp only [seedPartners, List.mem_append] at m
    rcases m with (m | m) | m
    · exact (seed _ _).flag_all _ m
    · exact a _ m
    · exact b _ m
  | map _ _ a | comap _ _ a =>
    intro u m
    simp only [seedPartners, List.mem_append] at m
    rcases m with m | m
    · exact (seed _ _).flag_all _ m
    · exact a _ m

theorem partners_all (h : Whole x) : ∀ u ∈ partners x, Whole u := by
  induction h with
  | base => simp [partners]
  | seed n e => exact seed_all n e
  | move _ _ a => exact a
  | add t r s a b =>
    intro u m
    simp only [partners, List.mem_append] at m
    rcases m with (m | m) | m
    · exact (cut t r s).flag_all _ m
    · exact a _ m
    · exact b _ m
  | cut t r s a b =>
    intro u m
    simp only [partners, List.mem_append] at m
    rcases m with (m | m) | m
    · exact (add t r s).flag_all _ m
    · exact a _ m
    · exact b _ m

open Presentation
set_option maxHeartbeats 1000000 in
/-- One rational term and one integral matrix work in every geometry at p. -/
theorem normalize (h : Whole x) (p : Nat.Primes) (w : ℕ) (b : x.width ≤ w) :
    ∃ U : Presentation i, ∀ A : ArithmeticGaussianGeometry,
      U.value A p = (place A p).scale w (x.run A p) := by
  classical
  induction h generalizing w with
  | base j => exact ⟨shifted p w (RankComparison.full j), fun A => unit A p w⟩
  | @seed j _ n e =>
    refine ⟨Presentation.join 1 (shifted p w e) (shifted p (w+n) (RankComparison.full j)),
      fun A => ?_⟩
    rw [value_join, matrix_eq_s, value_shifted, unit, Word.run]
    unfold MinimalSystems.trunc subInProof
    rw [sup_mem_hs_eq _ (A.isPure_and_localRank_eq_rank _ _).1.1
      ((place A p).scale_mem_C n _ h_ss_identity_mem),
      Nat.cast_add, ClosedSubmoduleSystem.single_eq_mul _ _ h_ss_identity_mem]
  | @move j _ z y _ ih =>
    rw [Word.width] at b
    have q : y.width ≤ (w : ℚ) + z := by linarith [neg_le_abs (z : ℚ)]
    have g : (0 : ℤ) ≤ (w : ℤ) + z := by exact_mod_cast y.width_nonneg.trans q
    let v := ((w : ℤ) + z).toNat
    have eq : (v : ℤ) = (w : ℤ) + z := Int.toNat_of_nonneg g
    have dq : (v : ℚ) = (w : ℚ) + z := by exact_mod_cast eq
    have dr : (v : ℝ) = (w : ℝ) + z := by exact_mod_cast eq
    obtain ⟨U, a⟩ := ih v (q.trans_eq dq.symm)
    refine ⟨U, fun A => ?_⟩
    rw [a, dr, Word.run, Rat.cast_intCast, ClosedSubmoduleSystem.single_eq_mul _ _ (y.marked A p)]
  | @add _ _ _ _ t y z _ _ ih ik =>
    rw [Word.width, max_le_iff] at b
    obtain ⟨U, a⟩ := ih w b.1
    obtain ⟨V, c⟩ := ik w b.2
    refine ⟨Presentation.join t U V, fun A => ?_⟩
    rw [value_join, a, c, Word.run, sup_mem_hs_eq _ ((place A p).map_mem_C t _ (y.marked A p))
      (z.marked A p), map_matrix_eq_units _ _ (y.marked A p)]
  | @cut _ _ _ _ t y z _ _ ih ik =>
    rw [Word.width, max_le_iff] at b
    obtain ⟨U, a⟩ := ih w b.1
    obtain ⟨V, c⟩ := ik w b.2
    refine ⟨Presentation.restrict t U V, fun A => ?_⟩
    rw [value_restrict, a, c, Word.run, comap_submodule_identity_range_gt_rel _ _
      (y.marked A p) (z.marked A p)]

end Whole

end HeightTest
