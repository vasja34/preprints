module

public import SmithLayers.Law

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes)
  {I : Type} [Fintype I] [DecidableEq I]

theorem prime_nonzero (r : ℕ) : (p.val : ℤ) ^ r ≠ 0 :=
  pow_ne_zero r (Int.natCast_ne_zero.mpr p.property.ne_zero)

theorem prime_order (r : ℕ) : padicValInt p.val ((p.val : ℤ) ^ r) = r := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [← Nat.cast_pow, padicValInt.of_nat, Nat.multiplicity_prime_pow]

omit [DecidableEq I] in
theorem floor_inside (n : ℕ) : floorAt D p I n ≤ (D.T p).o.pow I :=
  (D.T p).scale_le _ (Nat.cast_nonneg n) _ ClosedSubmoduleSystem.h_ss_identity_mem

omit [DecidableEq I] in
theorem floor_closed (n : ℕ) : floorAt D p I n ∈ (D.T p).C I :=
  (D.T p).scale_mem_C _ _ ClosedSubmoduleSystem.h_ss_identity_mem

include h

theorem step_scale {X : (D.T p).Sub I} (cx : X ∈ (D.T p).C I) (r : ℕ) :
    X.map (mulId I ((p.val : ℤ) ^ r)) = (D.T p).scale r X := by
  rw [mulId, (h.places p).typical _ cx _ (prime_nonzero p r), prime_order]

theorem step_floor (r : ℕ) :
    ((D.T p).o.pow I).map (mulId I ((p.val : ℤ) ^ r)) = floorAt D p I r :=
  step_scale h p ClosedSubmoduleSystem.h_ss_identity_mem r

theorem scale_floor (r n : ℕ) :
    (D.T p).scale r (floorAt D p I n) = floorAt D p I (r + n) := by
  rw [← step_scale h p (floor_closed p n), ← step_floor h p, Sub.h_identity,
    ← step_floor h p, pow_add]
  simp only [mulId, Matrix.smul_mul, Matrix.one_mul, smul_smul]

theorem multiply_floor (q : ℤ) (nq : q ≠ 0) (n : ℕ) :
    (floorAt D p I n).map (mulId I q) = floorAt D p I (padicValInt p.val q + n) := by
  rw [mulId, (h.places p).typical _ (floor_closed _ _) q nq, scale_floor h p]

theorem deeper {r n : ℕ} (le : r ≤ n) : floorAt D p I n ≤ floorAt D p I r := by
  rw [← Nat.sub_add_cancel le, ← scale_floor h p]
  exact (D.T p).scale_le _ (Nat.cast_nonneg _) _ (floor_closed _ _)

/-- Cancellation is confined to the origin. No assumption is made about
multiplication on elements outside it. -/
theorem cancel_inside (q : ℤ) (nq : q ≠ 0) (X : (D.T p).Sub I)
    (le : X ≤ (D.T p).o.pow I) :
    (D.T p).o.pow I ⊓ (X.map (mulId I q)).comap (mulId I q) = X := by
  have c := saturated h p (⊥ : D.q.M.Sub I) q nq
  rw [sp_zero h p] at c
  rw [Sub.algebra_map_eq_i, sup_comm X, ← inf_sup_assoc_of_le _ le, c, bot_sup_eq]

/-- Test a single scalar against the floor. Its valuation can exceed the
requested depth. Zero will be kept separate throughout. -/
theorem scalar_cut (T : D.q.M.Sub I) (q : ℤ) (nq : q ≠ 0) (n : ℕ) :
    D.sp p T ⊓ (floorAt D p I n).comap (mulId I q) =
      (D.T p).scale (↑(n - padicValInt p.val q) : ℝ) (D.sp p T) := by
  have a := (h.places p).pure T
  rw [← a.2.2 _ (Nat.cast_nonneg _)]
  change _ = D.sp p T ⊓ floorAt D p I (n - padicValInt p.val q)
  rcases le_total (padicValInt p.val q) n with le|le
  · have c := cancel_inside h p q nq _ (floor_inside p (D := D) (I := I)
      (n - padicValInt p.val q))
    rw [multiply_floor h p q nq, Nat.add_sub_of_le le] at c
    rw [← c, ← inf_assoc, inf_eq_left.mpr a.2.1]
  · rw [Nat.sub_eq_zero_of_le le, ← step_floor h p 0, pow_zero]
    have top : ((D.T p).o.pow I).map (mulId I q) ≤ floorAt D p I n := by
      rw [mulId, (h.places p).typical _ ClosedSubmoduleSystem.h_ss_identity_mem q nq]
      exact deeper h p le
    rw [show mulId I (1 : ℤ) = 1 by simp [mulId], Sub.matrix_eq_s,
      inf_eq_left.mpr a.2.1, inf_eq_left.mpr (a.2.1.trans (Sub.comap_submodule_iff.mp top))]

/-- Pulling back a thickened mark reduces the cutoff by precisely the
multiplicity already extracted. The proof uses A4 with S, not merely zero. -/
theorem pull_thickening (S T : D.q.M.Sub I) (r m : ℕ) :
    D.sp p T ⊓ (D.sp p S ⊔ floorAt D p I (r + m)).comap (mulId I ((p.val : ℤ) ^ r)) =
      D.sp p T ⊓ (D.sp p S ⊔ floorAt D p I m) := by
  let B := mulId I ((p.val : ℤ) ^ r)
  have e : floorAt D p I (r + m) = (floorAt D p I m).map B := by
    rw [← scale_floor h p, ← step_scale h p (floor_closed p m)]
  have st : ∀ x ∈ ((D.T p).o.pow I).1, @arithmeticAction ℤ _ (D.T p).W _ (D.T p).toSubmoduleSystem.mod I I _ B x ∈ (D.sp p S).1 ↔
      x ∈ (D.sp p S).1 := by
    intro x hx
    have g := saturated h p S _ (prime_nonzero p r)
    exact ⟨fun u => g.le (show x ∈ (_ ⊓ _ : (D.T p).Sub I).1 from ⟨hx,u⟩),
      fun u => (g.ge u).2⟩
  rw [e]
  apply Sub.ext
  intro y
  simp only [Sub.sub_matrix_eq, Sub.comap_submodule_eq_comap, Sub.coe_sup_subspace,
    Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_sup, Sub.spec_iff_top]
  constructor
  · rintro ⟨hy,u,hu,_,⟨z,hz,rfl⟩,eq⟩
    refine ⟨hy, y - z, ?_, z, hz, sub_add_cancel _ _⟩
    apply (st _ (((D.T p).o.pow I).1.sub_mem
      (((h.places p).pure T).2.1 hy) (floor_inside p m hz))).mp
    dsimp only [B] at eq ⊢
    rw [map_sub, ← eq, add_sub_cancel_right]
    exact hu
  · rintro ⟨hy,u,hu,z,hz,rfl⟩
    refine ⟨hy, _, (st u (((h.places p).pure S).2.1 hu)).mpr hu, _,
      ⟨z,hz,rfl⟩, (map_add _ _ _).symm⟩

end SmithLayers.Measure
