module

public import AbsoluteShtuka.Profiles.Boundary
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.ShiftUnderScaling

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem
open ArithmeticProofFramework.MapRelIffMapInfTheory AbsoluteShtuka.Realization
open scoped ENNReal
set_option maxHeartbeats 2400000

/-- On a finite interval the kernel and the missing part of the image
have equal length. Cancellation takes place only inside this interval. -/
theorem balance (M : Space) (V B : M.toSubmoduleSystem.Sub Unit) (t : Matrix Unit Unit ℤ)
    (sub : B ≤ V) (f : M.rel V B ≠ ⊤) (a : V.map t ≤ V) (b : B.map t ≤ B) :
    M.rel (V ⊓ B.comap t) B = M.rel V (V.map t ⊔ B) := by
  have i := sup_le a sub
  have k := le_inf sub (Sub.comap_submodule_iff.mp b)
  have u := M.rel_add k inf_le_left
  have v := M.rel_add le_sup_right i
  have d : M.rel (V.map t ⊔ B) B = M.rel V (V ⊓ B.comap t) := by
    rw [M.rel_inf, M.rel_map]
  rw [d] at v
  have c := (ENNReal.add_ne_top.mp (u ▸ f : M.rel V (V ⊓ B.comap t) + M.rel (V ⊓ B.comap t) B ≠ ⊤)).1
  apply (ENNReal.add_right_inj c).mp
  exact u.symm.trans (v.trans (add_comm _ _))

variable {T : ClosedSubmoduleSystem} {p : Nat.Primes}
namespace Window
variable (w : Window T p)

theorem scalar_image (q : ℤ) (e : q ≠ 0) :
    w.D.rel (⊤ : w.D.toSubmoduleSystem.Sub Unit) ((⊤ : w.D.toSubmoduleSystem.Sub Unit).map (mult q)) =
      padicValInt p q + w.M.rel w.V (w.V.map (mult q) ⊔ w.B) := by
  change w.M.rel (subProductSubmodules (hBA:=w.span) (⊤ : w.D.toSubmoduleSystem.Sub Unit))
    (subProductSubmodules (hBA:=w.span) _) = _
  erw [matrix_identity_product_submodules,sub_identity_product_submodules,w.low,rows,Sub.n_identity,
    Sub.n_identity,Sub.n_identity,cols_map,cols_sup,sup_bot_eq,cols_index,w.scalarLength _ e]

theorem scalar_kernel (q : ℤ) (e : q ≠ 0)
    (f : w.M.rel w.V w.B ≠ ⊤) (a : w.V.map (mult q) ≤ w.V) (b : w.B.map (mult q) ≤ w.B) :
    w.D.rel ((⊥ : w.D.toSubmoduleSystem.Sub Unit).comap (mult q)) ⊥ =
      w.M.rel w.V (w.V.map (mult q) ⊔ w.B) := by
  change w.M.rel (w.lift _) (w.lift _) = _
  have l : w.lift ((⊥ : w.D.toSubmoduleSystem.Sub Unit).comap (mult q)) =
      cols ⊥ (w.V ⊓ w.B.comap (mult q)) := by
    unfold lift
    erw [comap_submodule_identity_product_submodules,sub_identity_measured_systems,w.low,rows,
      Sub.n_identity,Sub.n_identity,Sub.n_identity,cols_pre,cols_inf,inf_comm _ w.U,w.regular _ e,inf_comm _ w.V]
  rw [l,w.bottom,Sub.n_identity,cols_index,w.M.rel_eq_zero_of_le (le_refl _),zero_add]
  exact balance _ _ _ _ w.included f a b
end Window

def tower (b : Bound T p) (h : ℕ) : Window T p :=
  ⟨b,b.d.app Unit (T.o.pow Unit),b.d.app Unit (T.scale h (T.o.pow Unit)),
    b.d.mono (T.scale_le _ (Nat.cast_nonneg h) _ h_ss_identity_mem)⟩

theorem gap (T : ClosedSubmoduleSystem) (h : ℕ) :
    T.rel (T.o.pow Unit) (T.scale h (T.o.pow Unit)) = h := by
  rw [SubalgebraIsFractionRingCondition.rel_scale_eq_card_mul (Nat.cast_nonneg h)]
  simp

theorem tower_gap (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (b : Bound (A.pl p).T p)
    (h : ℕ) (q : ℤ) (e : q ≠ 0) :
    b.M.rel (tower b h).V ((tower b h).V.map (mult q) ⊔ (tower b h).B) =
      (min (padicValInt p q) h : ℕ) := by
  let T := (A.pl p).T
  change b.M.rel (b.d.app Unit (T.o.pow Unit)) ((b.d.app Unit (T.o.pow Unit)).map (mult q) ⊔
    b.d.app Unit (T.scale h (T.o.pow Unit))) = _
  rw [← b.d.app_map,← b.d.app_sup,b.iso,mult,A.map_smul_eq_scale_padicValInt p _ h_ss_identity_mem q e]
  rcases le_total (padicValInt p q) h with a|a
  · rw [min_eq_left a,sup_eq_left.mpr (StrictSupLeSupRightTheory.sub_sub_cancel_pow_bound_le (Nat.cast_le.mpr a)),gap]
  · rw [min_eq_right a,sup_eq_right.mpr (StrictSupLeSupRightTheory.sub_sub_cancel_pow_bound_le (Nat.cast_le.mpr a)),gap]

/-- The ordered pair consists of the kernel length and the image deficit. -/
def readings (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (q : ℤ) : ℝ≥0∞ × ℝ≥0∞ :=
  ((A.pl p).T.rel ((⊥ : (localD A p).Sub Unit).comap (mult q)) ⊥,
    (A.pl p).T.rel (⊤ : (localD A p).Sub Unit) ((⊤ : (localD A p).Sub Unit).map (mult q)))

theorem readings_survive (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (q : ℤ) :
    readings (Domain.reduce A) p q = readings A p q := by
  let T := ((LocalCore.shrink A).pl p).T
  let f := Domain.inc T
  apply Prod.ext
  · change T.rel (f.app Unit ((⊥ : (Domain.core T).Sub Unit).comap (mult q))) (f.app Unit ⊥) =
      T.rel ((⊥ : T.Sub Unit).comap (mult q)) ⊥
    rw [Hom.app_comap,Hom.app_eq_bot]
  · change T.rel (f.app Unit ⊤) (f.app Unit ((⊤ : (Domain.core T).Sub Unit).map (mult q))) =
      T.rel (⊤ : T.Sub Unit) ((⊤ : T.Sub Unit).map (mult q))
    rw [Hom.app_map,Hom.app_eq_top]

theorem readings_forced {A B : ArithmeticGaussianGeometry} (h : MeasuredAt A B p) (q : ℤ) :
    readings A p q = readings B p q := by
  obtain ⟨f,m⟩ := h
  apply Prod.ext
  · have e := m ((⊥ : (localD A p).Sub Unit).comap (mult q)) ⊥
    rw [Hom.app_comap,Hom.app_eq_bot] at e
    exact e.symm
  · have e := m ⊤ ((⊤ : (localD A p).Sub Unit).map (mult q))
    rw [Hom.app_map,Hom.app_eq_top] at e
    exact e.symm

abbrev Depth := Nat.Primes → ℕ
variable (A : ArithmeticGaussianGeometry)
def levels (h : Depth) : Family A :=
  fun p => tower (uniform_bound A p).some (h p)
def deep (h : Depth) := Family.result (levels A h)

theorem deep_verified (h : Depth) (a : Verified A) :
    Verified (deep A h) ∧ (deep A h).toGaussianGeometry = A.toGaussianGeometry ∧
    (deep A h).res = A.res := ⟨Family.verified _ a,rfl,rfl⟩

theorem depth_formula (h : Depth) (p : Nat.Primes) (q : ℤ) (e : q ≠ 0) :
    readings (deep A h) p q =
      (↑(min (padicValInt p q) (h p)), (padicValInt p q : ℝ≥0∞) + (min (padicValInt p q) (h p) : ℕ)) := by
  let T := (A.pl p).T
  let b := (uniform_bound A p).some
  let w := levels A h p
  have small (X : T.Sub Unit) (x : X ∈ T.C Unit) :
      (b.d.app Unit X).map (mult q) ≤ b.d.app Unit X := by
    rw [← b.d.app_map,mult,A.map_smul_eq_scale_padicValInt p _ x q e]
    exact b.d.mono (T.scale_le _ (Nat.cast_nonneg _) _ x)
  have f : w.M.rel w.V w.B ≠ ⊤ := by
    change b.M.rel (b.d.app Unit (T.o.pow Unit)) (b.d.app Unit (T.scale (h p) (T.o.pow Unit))) ≠ ⊤
    rw [b.iso,gap]
    exact ENNReal.natCast_ne_top _
  have x : w.V.map (mult q) ≤ w.V := small _ h_ss_identity_mem
  have y : w.B.map (mult q) ≤ w.B := small _ (T.scale_mem_C _ _ h_ss_identity_mem)
  unfold deep Family.result
  rw [readings_survive]
  exact Prod.ext ((w.scalar_kernel q e f x y).trans (tower_gap A p b (h p) q e))
    ((w.scalar_image q e).trans (congrArg (fun z => (padicValInt p q : ℝ≥0∞) + z) (tower_gap A p b (h p) q e)))

/-- A power of the prime distinguishes unequal depths in either direction. -/
theorem depth_separates {h k : Depth} (d : h p ≠ k p) :
    ¬ MeasuredAt (deep A h) (deep A k) p ∧ ¬ MeasuredAt (deep A k) (deep A h) p := by
  let : Fact p.val.Prime := ⟨p.2⟩
  let n := max (h p) (k p)
  let q : ℤ := ↑(p.val ^ n)
  have e : q ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero _ p.2.ne_zero)
  have v : padicValInt p q = n := padicValInt.of_nat.trans (Nat.multiplicity_prime_pow _)
  have u : readings (deep A h) p q ≠ readings (deep A k) p q := by
    intro r
    rw [depth_formula A h p q e,depth_formula A k p q e,v,
      min_eq_right (le_max_left _ _),min_eq_right (le_max_right _ _)] at r
    exact d (Nat.cast_injective (R:=ℝ≥0∞) (Prod.mk.inj r).1)
  exact ⟨fun m => u (readings_forced m q), fun m => u (readings_forced m q).symm⟩

open Cardinal
abbrev Panel := Nat.Primes → Finset ℤ
variable (L : Panel)
def cutoff (p : Nat.Primes) := max 1 ((L p).sup (padicValInt p))
def depths (s : Construction.Mask) : Depth := fun p => cutoff L p + (s p).toNat
def hidden (s : Construction.Mask) := deep A (depths L s)

/-- The finite list is allowed to vary arbitrarily with the prime. -/
theorem hidden_agreement (s t : Construction.Mask) (p : Nat.Primes) (q : ℤ) (e : q ≠ 0)
    (test : q ∈ L p ∨ ∃ l : Nat.Primes, q = (l.val : ℤ)) :
    readings (hidden A L s) p q = readings (hidden A L t) p q := by
  have v : padicValInt p q ≤ cutoff L p := by
    rcases test with a|⟨l,rfl⟩
    · exact (Finset.le_sup (f:=padicValInt p) a).trans (le_max_right _ _)
    apply le_trans _ (le_max_left _ _)
    let : Fact p.val.Prime := ⟨p.2⟩
    by_cases d : p.val = l.val
    · rw [← d,padicValInt_self]
    · rw [padicValInt.of_nat,multiplicity_eq_zero_of_not_dvd
        (mt (Nat.prime_dvd_prime_iff_eq p.2 l.2).mp d)]
      exact Nat.zero_le _
  have low (x : Construction.Mask) : padicValInt p q ≤ depths L x p :=
    v.trans (Nat.le_add_right _ _)
  rw [hidden,hidden,depth_formula _ _ _ _ e,depth_formula _ _ _ _ e,min_eq_left (low s),min_eq_left (low t)]

theorem hidden_separation {s t : Construction.Mask} (d : s ≠ t) :
    ∃ p, ¬ MeasuredAt (hidden A L s) (hidden A L t) p ∧ ¬ MeasuredAt (hidden A L t) (hidden A L s) p := by
  obtain ⟨p,b⟩ := Function.ne_iff.mp d
  refine ⟨p, depth_separates A (h:=depths L s) (k:=depths L t) ?_⟩
  unfold depths
  intro e
  have h := Nat.add_left_cancel e
  cases u : s p <;> cases v : t p <;> simp_all

theorem hidden_continuum : #(Set.range (hidden A L)) = 𝔠 := by
  have k : Function.Injective (hidden A L) := by
    intro s t e
    by_contra d
    obtain ⟨p,a,_⟩ := hidden_separation A L d
    rw [e] at a
    exact a ⟨Hom.idImpl _,fun _ _ => rfl⟩
  simpa [Construction.Mask, mk_arrow, mk_eq_aleph0 Nat.Primes] using mk_range_eq_of_injective k

#print axioms deep_verified
#print axioms depth_formula
#print axioms depth_separates
#print axioms hidden_agreement
#print axioms hidden_separation
#print axioms hidden_continuum

end AbsoluteShtuka.Profiles
