module

public import BeyondFixedMarks.Escape
public import BeyondFixedMarks.Observers

@[expose] public section

/-! Exact bounded destinations with outward offsets. No common offset is assumed. -/

noncomputable section
namespace BeyondFixedMarks.Local
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison Filter Topology HeightTest HeightTest.FirstDepth
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
open IntegralRealization Matrix

open ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory

variable {A : ArithmeticGaussianGeometry} {p : Nat.Primes} {i : Type} [Fintype i]
  {X Y : (place A p).Sub i}

def ceilingAt (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (i : Type) [Fintype i] (w : ℕ) :=
  (place A p).scale (-(w : ℝ)) ((place A p).o.pow i)

def destination (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n w : ℕ) (U : Presentation i) :=
  (place A p).scale (-(w : ℝ)) (test A p (n+w) U)

theorem range_at (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n w : ℕ) (U : Presentation i) :
    floorAt A p i n ≤ destination A p n w U ∧ destination A p n w U ≤ ceilingAt A p i w := by
  have h := base_range A p (n+w) U
  have c := (place A p).L_le_C _ (test_lattice A p (n+w) U)
  have v := (monotone_in_proof (-(w : ℝ))
    ((place A p).scale_mem_C _ _ h_ss_identity_mem) c).mpr h.1
  rw [← ClosedSubmoduleSystem.single_eq_mul _ _ h_ss_identity_mem,Nat.cast_add,
    neg_add_eq_sub,add_sub_cancel_right] at v
  exact ⟨v,(monotone_in_proof _ c h_ss_identity_mem).mpr h.2⟩

def displaced (n w : ℕ) (U : Presentation i) : Script i :=
  ⟨.move ((-(w : ℤ)) : ℤ) (as_word (n+w) U).val,
    .move (-(w : ℤ)) (as_word (n+w) U).property⟩

theorem displaced_eq (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n w : ℕ)
    (U : Presentation i) : valAt A p (displaced n w U) = destination A p n w U := by
  unfold valAt displaced
  dsimp only
  rw [Word.run,Rat.cast_intCast,Int.cast_neg,Int.cast_natCast]
  unfold destination
  rw [← word_eq]

theorem scale_tube (z : X ∈ (place A p).C i) (n w : ℕ) :
    (place A p).scale (-(w : ℝ))
      (tube A p (n+w) ((place A p).scale w X)) = tube A p n X := by
  unfold tube subInProof
  rw [sup_mem_hs_eq _ ((place A p).scale_mem_C _ _ z)
      ((place A p).scale_mem_C _ _ h_ss_identity_mem),
    ← ClosedSubmoduleSystem.single_eq_mul _ _ z,neg_add_cancel,s_identity z,
    ← ClosedSubmoduleSystem.single_eq_mul _ _ h_ss_identity_mem,Nat.cast_add,
    neg_add_eq_sub,add_sub_cancel_right]

def clippedAt (p : Nat.Primes) (w : ℕ) (x : Script i) : Presentation i :=
  project p ⟨.move (w : ℤ) x.val, .move (w : ℤ) x.property⟩

theorem clipped_eq (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n w : ℕ) (x : Script i) :
    destination A p n w (clippedAt p w x) =
      tube A p n (valAt A p x ⊓ ceilingAt A p i w) := by
  unfold destination test clippedAt
  rw [project_eq]
  unfold valAt
  dsimp only
  rw [Word.run, Rat.cast_intCast,Int.cast_natCast]
  let a := x.val.marked A p
  let b := (place A p).scale_mem_C (-(w : ℝ)) ((place A p).o.pow i) h_ss_identity_mem
  have c : ((x.val.run A p) ⊓ ceilingAt A p i w) ∈ (place A p).C i :=
    ((place A p).C i).inf_mem a b
  conv_rhs => rw [← scale_tube c n w]
  unfold ceilingAt
  rw [inf_mem_hs_eq _ a b,← ClosedSubmoduleSystem.single_eq_mul _ _ h_ss_identity_mem,
    add_neg_cancel,s_identity h_ss_identity_mem]

/-- Even the chosen shift and the matrix at a finite word are common to the geometries. -/
theorem word_destination (p : Nat.Primes) (n : ℕ) (x : Script i) :
    ∃ (w : ℕ) (U : Presentation i), ∀ A : ArithmeticGaussianGeometry,
      destination A p n w U = tube A p n (valAt A p x) := by
  let w := ⌈x.val.width⌉₊
  obtain ⟨U,h⟩ := x.property.normalize p w (Nat.le_ceil _)
  exact ⟨w,U,fun A => by rw [destination,test,h]; exact scale_tube (x.val.marked A p) n w⟩

def AtShift (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n w : ℕ) (X : (place A p).Sub i) :=
  ∃ u : ℕ → Presentation i,
    Tendsto (fun k => destination A p n w (u k)) atTop (𝓝 (tube A p n X))

theorem at_shift (n w : ℕ) :
    AtShift A p n w X ↔ Near A p (tube A p n X) ∧ X ≤ ceilingAt A p i w := by
  constructor
  · rintro ⟨u,t⟩
    have e := Both.sup_lim t (tendsto_const_nhds (x := ceilingAt A p i w))
    have q : Tendsto (fun _ : ℕ => ceilingAt A p i w) atTop
        (𝓝 (tube A p n X ⊔ ceilingAt A p i w)) :=
      e.congr fun k => sup_eq_right.mpr (range_at A p n w (u k)).2
    exact ⟨⟨fun k => displaced n w (u k),t.congr fun k => (displaced_eq _ _ _ _ _).symm⟩,
      le_sup_left.trans (sup_eq_right.mp (tendsto_nhds_unique q tendsto_const_nhds))⟩
  · rintro ⟨⟨u,t⟩,b⟩
    have f : floorAt A p i n ≤ ceilingAt A p i w :=
      sub_add_cancel_sub_nonneg_le ((neg_nonpos.mpr (Nat.cast_nonneg w)).trans (Nat.cast_nonneg n))
        h_ss_identity_mem
    have e := tendsto_gt_inst_complete_space_sub t (tendsto_const_nhds (x := ceilingAt A p i w))
    have q := Both.sup_lim e (tendsto_const_nhds (x := floorAt A p i n))
    rw [inf_eq_left.mpr (show tube A p n X ≤ ceilingAt A p i w from sup_le b f),
      sup_eq_left.mpr (show floorAt A p i n ≤ tube A p n X from le_sup_right)] at q
    exact ⟨fun k => clippedAt p w (u k),q.congr fun k => (clipped_eq _ _ _ _ _).symm⟩

theorem moving (n : ℕ) : Near A p (tube A p n Y) ↔
    ∃ (w : ℕ → ℕ) (u : ℕ → Presentation i),
      Tendsto (fun k => destination A p n (w k) (u k)) atTop (𝓝 (tube A p n Y)) := by
  constructor
  · rintro ⟨x,t⟩
    choose w u h using fun k => word_destination p n (x k)
    have e := Both.sup_lim t (tendsto_const_nhds (x := floorAt A p i n))
    rw [sup_eq_left.mpr (show floorAt A p i n ≤ tube A p n Y from le_sup_right)] at e
    exact ⟨w,u,e.congr fun k => (h k A).symm⟩
  · rintro ⟨w,u,t⟩
    exact ⟨fun k => displaced n (w k) (u k),t.congr fun k => (displaced_eq _ _ _ _ _).symm⟩

def excess (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (X Y : (place A p).Sub i)
    (n w : ℕ) (U : Presentation i) : ℝ≥0∞ :=
  (place A p).rel X (destination A p n w U) - (place A p).rel Y (destination A p n w U)

theorem shifted_cost (X : (place A p).Sub i) (n w : ℕ) (U : Presentation i) :
    (place A p).rel (tube A p n X) (destination A p n w U) =
      (place A p).rel X (destination A p n w U) := by
  rw [tube,subInProof,sup_comm]
  exact (place A p).rel_identity_trans (range_at A p n w U).1 X

theorem two_sided (X Y : (place A p).Sub i) (n w : ℕ) (U : Presentation i) :
    excess A p X Y n w U ≤ (place A p).rel (tube A p n X) (tube A p n Y) ∧
    (place A p).rel (tube A p n X) (tube A p n Y) ≤
      excess A p X Y n w U + edist (tube A p n Y) (destination A p n w U) := by
  let T := place A p
  let V := tube A p n X
  let W := tube A p n Y
  let Z := destination A p n w U
  rw [excess,← shifted_cost X n w U,← shifted_cost Y n w U]
  refine ⟨tsub_le_iff_right.mpr (T.rel_bound_trans V W Z),?_⟩
  change T.rel V W ≤ (T.rel V Z - T.rel W Z) + (T.rel W Z + T.rel Z W)
  rw [← add_assoc]
  exact (T.rel_bound_trans V Z W).trans (add_le_add_left le_tsub_add _)

theorem recover_moving (X : (place A p).Sub i) (n : ℕ) (a : Near A p (tube A p n Y)) :
    (place A p).rel (tube A p n X) (tube A p n Y) = ⨆ w, ⨆ U, excess A p X Y n w U := by
  obtain ⟨w,u,t⟩ := (moving n).mp a
  let b := ⨆ w, ⨆ U, excess A p X Y n w U
  have d : Tendsto (fun k => edist (tube A p n Y) (destination A p n (w k) (u k)))
      atTop (𝓝 0) := by
    simpa only [edist_self] using (tendsto_const_nhds (x := tube A p n Y)).edist t
  have e : Tendsto (fun k => b + edist (tube A p n Y) (destination A p n (w k) (u k)))
      atTop (𝓝 b) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := b)).add d
  refine le_antisymm (ge_of_tendsto' e fun k => ?_)
    (iSup_le fun v => iSup_le fun U => (two_sided X Y n v U).1)
  have f : excess A p X Y n (w k) (u k) ≤ b :=
    (le_iSup (excess A p X Y n (w k)) (u k)).trans
      (le_iSup (fun v => ⨆ U, excess A p X Y n v U) (w k))
  exact (two_sided X Y n (w k) (u k)).2.trans (add_le_add_left f _)

theorem unrestricted (z : X ∈ (place A p).C i) (Y : Window A p i) :
    (place A p).rel X Y.val = ⨆ n, ⨆ w, ⨆ U, excess A p X Y.val n w U := by
  rw [StrictSupLeSupRightTheory.rel_identity_shift_add_bot_mem z Y.property.1]
  exact iSup_congr fun n => recover_moving X n (Y.property.2 n)

theorem fixed_failure (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    ∃ Y : Window A p Unit, Y.val ∈ (place A p).L Unit ∧
      (∀ (n : ℕ) (w : ℝ), ¬ Raw A p ((place A p).scale w (tube A p n Y.val))) ∧
      ∀ n w : ℕ, ¬ AtShift A p n w Y.val := by
  obtain ⟨Y,z,_,_,_,h,r⟩ := Escape.separation A p
  exact ⟨Y,z,r,fun n w t => h w ((at_shift n w).mp t).2⟩

end BeyondFixedMarks.Local

