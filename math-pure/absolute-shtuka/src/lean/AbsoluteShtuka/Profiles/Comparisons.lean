module

public import AbsoluteShtuka.Profiles.Depth

@[expose] public section

/-!
Consequences of the local measurements.
The import supplies the actual realizations, their verification and their scalar laws.
The intermediate systems of a chain need satisfy no minimality condition.
-/

noncomputable section

/-! Recover the closed submodules and lattice predicate even after both restrictions. -/
namespace AbsoluteShtuka.Profiles
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem AbsoluteShtuka.Realization AbsoluteShtuka.Realization.LocalCore

namespace Window
variable {T : ClosedSubmoduleSystem} {p : Nat.Primes} (w : Window T p) {i : Type} [Fintype i]

def pre (E : Sublattice (T.Sub i)) (h : E ≤ T.C i)
    (L : Sublattice (w.model.Sub i)) : Sublattice (T.Sub i) where
  carrier := {X | X ∈ E ∧ w.app X ∈ L}
  supClosed' := fun _ x _ y => ⟨E.sup_mem x.1 y.1,by
    rw [w.join (h x.1) (h y.1)]; exact L.sup_mem x.2 y.2⟩
  infClosed' := fun _ x _ y => ⟨E.inf_mem x.1 y.1,by
    rw [w.meet (h x.1) (h y.1)]; exact L.inf_mem x.2 y.2⟩

def pullPair (R : Pair w.model) : Pair T where
  lat i _ := w.pre (T.L i) (T.L_le_C i) (R.lat i)
  cl i _ := w.pre (T.C i) le_rfl (R.cl i)
  small _ _ _ h := h.1
  inside _ _ _ h := h.1
  sub i _ _ h := ⟨lc h.1,R.sub i h.2⟩
  basic i _ := ⟨T.pow_mem i,by rw [w.unit]; exact R.basic i⟩
  inv t X x Y y := ⟨T.inf_comap_mem _ _ x.1 _ y.1,by
    rw [w.pull _ (lc x.1) (lc y.1)]; exact R.inv t _ x.2 _ y.2⟩
  add t X x Y y := ⟨T.map_sup_mem _ _ x.1 _ y.1,by
    rw [w.join (T.map_mem_C _ _ (lc x.1)) (lc y.1),w.image _ (lc x.1)]
    exact R.add t _ x.2 _ y.2⟩
  split t s e := ⟨fun X x => ⟨(T.map_mem' _ _ e).1 _ x.1,by
    rw [w.image _ (lc x.1)]; exact (R.split t s e).1 _ x.2⟩,
    fun X x => ⟨(T.map_mem' _ _ e).2 _ x.1,by
      rw [w.split e (lc x.1)]; exact (R.split t s e).2 _ x.2⟩⟩
  sum X x Y y := ⟨T.directSum_mem _ x.1 _ y.1,by
    rw [w.direct (lc x.1) (lc y.1)]; exact R.sum _ x.2 _ y.2⟩
  closed := by
    intro j _ X Y h t
    have y := T.closed X Y (fun n => (h n).1) t
    refine ⟨y,R.closed (fun n => w.app (X n)) _ (fun n => (h n).2) ?_⟩
    exact t.congr fun n => congrArg₂ (· + ·) (w.index (lc (h n).1) (lc y)).symm
      (w.index (lc y) (lc (h n).1)).symm
  shift t _ _ X x := ⟨h_s_tendsto_mem _ x.1,by rw [← w.at_scale _ (lc x.1)]; exact R.shift t _ x.2⟩
  zero j _ := ⟨T.bot_mem' _,by rw [w.zero]; exact R.zero _⟩
  map t X x := ⟨T.map_mem_C _ _ x.1,by rw [w.image _ x.1]; exact R.map t _ x.2⟩
  pull t X x Y y := ⟨T.inf_comap_mem_C _ _ x.1 _ y.1,by rw [w.pull _ x.1 y.1]; exact R.pull t _ x.2 _ y.2⟩
  diag X x Y y := ⟨T.directSum_mem_C _ x.1 _ y.1,by rw [w.direct x.1 y.1]; exact R.diag _ x.2 _ y.2⟩
  scale t _ _ X x := ⟨T.scale_mem_C _ _ x.1,by rw [← w.at_scale _ x.1]; exact R.scale t _ x.2⟩
  thicken t _ _ X x := ⟨T.sup_scale_mem_L _ _ x.1,by rw [w.tube _ x.1]; exact R.thicken t _ x.2⟩
  limit := by
    intro j _ X h e
    obtain ⟨Y,y,l⟩ := T.limit X (fun n => (h n).1) e
    obtain ⟨Z,z,k⟩ := R.limit (fun n => w.app (X n)) (fun n => (h n).2)
      (fun n => (congrArg w.app (e n)).trans (w.tube n (lc (h (n+1)).1)))
    have a : w.app Y = Z := unique_limit (T:=w.model) ⟨Y,y,rfl⟩ (R.inside _ z) fun n =>
      (w.tube n y).symm.trans ((congrArg w.app (l n)).trans (k n).symm)
    exact ⟨Y,⟨y,a.symm ▸ z⟩,l⟩
end Window

namespace Family
variable {A : ArithmeticGaussianGeometry} (F : Family A) (p : Nat.Primes)
def pull (R : Allowed (rehouse F) p) : Allowed A p where
  toPair := (F p).pullPair R.toPair
  points X := ⟨member p X,R.points X⟩
  action g _ _ X x := ⟨(A.localAct p).mem g X x.1,by
    rw [← (F p).moves (A.localAct p) g x.1]
    exact R.action g _ x.2⟩

/-- Pulling an admissible pair back to a minimal input forces both images to survive. -/
theorem same (ha : Verified A) (R : Allowed (rehouse F) p) (i : Type) [Fintype i] :
    R.lat i = (F p).latt i ∧ R.cl i = (F p).cls i := by
  obtain ⟨l,c⟩ := (ha.minimal.2 p).1.1 (pull F p R) i
  constructor
  · refine le_antisymm (R.small i) ?_
    rintro _ ⟨X,x,rfl⟩
    have y : X ∈ (pull F p R).lat i := by rw [l]; exact x
    exact y.2
  · refine le_antisymm (R.inside i) ?_
    rintro _ ⟨X,x,rfl⟩
    have y : X ∈ (pull F p R).cl i := by rw [c]; exact x
    exact y.2

end Family
end AbsoluteShtuka.Profiles

namespace AbsoluteShtuka.Profiles.Family
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem AbsoluteShtuka.Realization

variable {A : ArithmeticGaussianGeometry} (F : Family A) (p : Nat.Primes) (ha : Verified A)
abbrev before := ((LocalCore.shrink (rehouse F)).pl p).T
abbrev after := ((result F).pl p).T
abbrev old := (A.pl p).T
variable {i j : Type} [Fintype i] [Fintype j]

include ha in
theorem inner {X : (old (A:=A) p).Sub i} (h : X ∈ (A.pl p).T.C i) :
    (F p).app X ∈ (before F p).C i := by
  change (F p).app X ∈ (LocalCore.least (rehouse F) p).cl i
  rw [(same F p ha _ i).2]
  exact ⟨_,h,rfl⟩

def send (X : (A.pl p).T.C i) : (after F p).C i :=
  ⟨Domain.pack (before F p) ((F p).app X.1)
    ((Domain.least (before F p)).contains i (inner F p ha X.2)),inner F p ha X.2⟩

theorem order (X Y : (A.pl p).T.C i) : send F p ha X ≤ send F p ha Y ↔ X ≤ Y :=
  (F p).order X.2 Y.2
theorem onto (Y : (after F p).C i) : ∃ X : (A.pl p).T.C i, send F p ha X = Y := by
  have h : Domain.up (before F p) Y.val ∈ (LocalCore.least (rehouse F) p).cl i := Y.property
  rw [(same F p ha _ i).2] at h
  obtain ⟨X,x,e⟩ := h
  exact ⟨⟨X,x⟩,Subtype.ext (Domain.inject (before F p) e)⟩

/-- The order isomorphism after restricting both the closed classes and the full domain. -/
def coreIso (i : Type) [Fintype i] : (A.pl p).T.C i ≃o (after F p).C i where
  toEquiv := Equiv.ofBijective (send F p ha) ⟨fun X Y e =>
    le_antisymm ((order F p ha X Y).mp e.le) ((order F p ha Y X).mp e.ge),onto F p ha⟩
  map_rel_iff' := order F p ha _ _

theorem cost (X Y : (A.pl p).T.C i) :
    (after F p).rel (coreIso F p ha i X).val (coreIso F p ha i Y).val =
      (A.pl p).T.rel X.val Y.val := (F p).index X.2 Y.2

theorem lattice (X : (A.pl p).T.C i) :
    (coreIso F p ha i X).val ∈ (after F p).L i ↔ X.val ∈ (A.pl p).T.L i := by
  change (F p).app X.val ∈ (LocalCore.least (rehouse F) p).lat i ↔ _
  rw [(same F p ha _ i).1]
  constructor
  · rintro ⟨Y,y,e⟩
    exact (F p).faithful (Window.lc y) X.2 e ▸ y
  · exact fun x => ⟨_,x,rfl⟩

theorem marked (X : A.M.Sub i) :
    (coreIso F p ha i ⟨A.realize p X,member p X⟩).val = (result F).realize p X := rfl

theorem scale (s : ℝ) (X : (A.pl p).T.C i) :
    (coreIso F p ha i ⟨_,(A.pl p).T.scale_mem_C s _ X.2⟩).val =
      (after F p).scale s (coreIso F p ha i X).val := by
  apply Domain.inject (before F p)
  exact ((F p).at_scale s X.2).symm.trans
    (Domain.scale_up (before F p) s _ (coreIso F p ha i X).2).symm

theorem linear (t : Matrix j i ℤ) (X : (A.pl p).T.C i) :
    (coreIso F p ha j ⟨_,(A.pl p).T.map_mem_C t _ X.2⟩).val = (coreIso F p ha i X).val.map t :=
  Domain.inject (before F p) ((F p).image t X.2)

theorem pullback (t : Matrix j i ℤ) (X : (A.pl p).T.C i) (Y : (A.pl p).T.C j) :
    (coreIso F p ha i ⟨_,(A.pl p).T.inf_comap_mem_C t _ X.2 _ Y.2⟩).val =
      (coreIso F p ha i X).val ⊓ (coreIso F p ha j Y).val.comap t :=
  Domain.inject (before F p) ((F p).pull t X.2 Y.2)

theorem direct (X : (A.pl p).T.C i) (Y : (A.pl p).T.C j) :
    (coreIso F p ha (i ⊕ j) ⟨_,(A.pl p).T.directSum_mem_C _ X.2 _ Y.2⟩).val =
      (coreIso F p ha i X).val.directSum (coreIso F p ha j Y).val :=
  Domain.inject (before F p) ((F p).direct X.2 Y.2)

theorem motion (g : Spec.Perm) (X : (A.pl p).T.C i) :
    (coreIso F p ha i ⟨_,(A.localAct p).mem g _ X.2⟩).val =
      ((result F).localAct p).app g (coreIso F p ha i X).val := by
  apply Domain.inject (before F p)
  exact ((F p).moves (A.localAct p) g X.2).symm.trans
    (Domain.moves ((LocalCore.shrink (rehouse F)).localAct p) g (coreIso F p ha i X).2).symm

end AbsoluteShtuka.Profiles.Family

namespace AbsoluteShtuka.Profiles
open ArithmeticProofFramework AbsoluteShtuka.Realization
open scoped ENNReal

open AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull in
/-- Fix the rational and local data first. A bijective family on the special
submodule systems exists precisely when every target fibre is generated. -/
theorem generated_iff (r : Extensions) (h : FixedRanks (target r)) :
    (∀ p, Generated (target r) p) ↔
    ∃! f : arrows r, Marked r f ∧
      ∀ p i [Fintype i], Function.Bijective ((f p).app i) := by
  constructor
  · intro gen
    obtain ⟨f,mark,u⟩ := unique_finite r h
    exact ⟨f, ⟨mark, fun p => (automatic r h f mark p).2.mpr (gen p)⟩, fun g hg => u g hg.1⟩
  · rintro ⟨f,⟨mark,bij⟩,_⟩ p
    exact (automatic r h f mark p).2.mp (bij p)

namespace Comparison

/-- The local maps at different primes need not come from a single global morphism. -/
def Maps (A B : ArithmeticGaussianGeometry) : Prop := ∀ p, MeasuredAt A B p

/-- Finite chains of maps in either direction, including chains of length zero. -/
abbrev Linked := Relation.EqvGen Maps

variable {A B : ArithmeticGaussianGeometry}

theorem invariant {α : Type*} (f : ArithmeticGaussianGeometry → α)
    (rule : ∀ {X Y}, Maps X Y → f X = f Y) (c : Linked A B) : f A = f B := by
  induction c with
  | rel _ _ m => exact rule m
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

theorem regular_link {r s : Profile} (c : Linked (regularModel A r) (regularModel B s)) :
    r = s := by
  funext p
  apply Subtype.ext
  have e := congrArg ENNReal.toReal
    (invariant (fun X => width X p) (fun m => width_forced (m p)) c)
  change (width (regularModel A r) p).toReal = (width (regularModel B s) p).toReal at e
  rw [(widths A p r).2, (widths B p s).2,
    ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (r p).2.1, ENNReal.toReal_ofReal (s p).2.1] at e
  exact add_left_cancel e

theorem kernel_link {r s : Profile} (c : Linked (realize A r) (realize B s)) : r = s := by
  funext p
  apply Subtype.ext
  have e := invariant (fun X => amount X p) (fun m => forced (m p)) c
  change amount (realize A r) p = amount (realize B s) p at e
  rw [measured A p r, measured B p s] at e
  exact ENNReal.ofReal_eq_ofReal_iff (r p).2.1 (s p).2.1 |>.mp e

theorem no_common {X Y : ArithmeticGaussianGeometry} (h : ¬ Linked X Y)
    (Z : ArithmeticGaussianGeometry) :
    ¬ (Maps Z X ∧ Maps Z Y) ∧ ¬ (Maps X Z ∧ Maps Y Z) := by
  constructor
  · exact fun ⟨f, g⟩ => h (.trans _ _ _ (.symm _ _ (.rel _ _ f)) (.rel _ _ g))
  · exact fun ⟨f, g⟩ => h (.trans _ _ _ (.rel _ _ f) (.symm _ _ (.rel _ _ g)))

/-- Two verified, torsion-free examples obstruct both universal directions. -/
theorem regular_obstruction :
    ∃ X Y : ArithmeticGaussianGeometry, Verified X ∧ Verified Y ∧
      (∀ p, Regular X p ∧ Regular Y p) ∧ ¬ Linked X Y ∧
      ∀ Z, ¬ (Maps Z X ∧ Maps Z Y) ∧ ¬ (Maps X Z ∧ Maps Y Z) := by
  have d : clear ≠ full := by
    intro e
    have t := congrArg (fun r : Profile => (r ⟨2,Nat.prime_two⟩).val) e
    exact zero_ne_one (α := ℝ) t
  have b : ¬ Linked (regularModel Ω clear) (regularModel Ω full) :=
    fun c => d (regular_link c)
  have s := (spectrum verified).2.1
  exact ⟨_, _, (s clear).1, (s full).1,
    fun p => ⟨((s clear).2 p).1, ((s full).2 p).1⟩, b, no_common b⟩

end Comparison

namespace DepthTest

/-- The panel at a prime can be empty, finite or infinite. Zero is never tested. -/
abbrev Tests := Nat.Primes → Set ℤ
def Positive (h : Depth) : Prop := ∀ p, 0 < h p
def Agree (A : ArithmeticGaussianGeometry) (S : Tests) (h k : Depth) : Prop :=
  ∀ p, ∀ a ∈ S p, a ≠ 0 → readings (deep A h) p a = readings (deep A k) p a
def Reaches (S : Tests) (p : Nat.Primes) (n : ℕ) : Prop :=
  ∃ a ∈ S p, a ≠ 0 ∧ n < padicValInt p a

variable (A : ArithmeticGaussianGeometry) (S : Tests) (h k : Depth)

/-- Exact description of the fibre of a panel, including its boundary. -/
theorem agree_iff : Agree A S h k ↔
    ∀ p, h p ≠ k p → ¬ Reaches S p (min (h p) (k p)) := by
  constructor
  · intro m p ne
    rintro ⟨a,mem,nz,v⟩
    have r := m p a mem nz
    rw [depth_formula A h p a nz, depth_formula A k p a nz] at r
    have e := Nat.cast_injective (R := ℝ≥0∞) (Prod.mk.inj r).1
    omega
  · intro b p a mem nz
    rw [depth_formula A h p a nz, depth_formula A k p a nz]
    have e : min (padicValInt p a) (h p) = min (padicValInt p a) (k p) := by
      by_cases t : h p = k p
      · rw [t]
      · have d : ¬ min (h p) (k p) < padicValInt p a := fun v => b p t ⟨a,mem,nz,v⟩
        omega
    rw [e]

theorem unique_iff (pos : Positive h) :
    (∀ j, Positive j → Agree A S h j → h = j) ↔ ∀ p, Reaches S p (h p) := by
  constructor
  · intro u p
    by_contra miss
    let j : Depth := fun q => if q = p then h q + 1 else h q
    have posj : Positive j := by
      intro q
      dsimp [j]
      split
      · exact Nat.succ_pos _
      · exact pos q
    have eq : Agree A S h j := by
      apply (agree_iff A S h j).mpr
      intro q diff
      by_cases e : q = p
      · subst q
        simpa [j] using miss
      · exact False.elim (diff (by simp [j,e]))
    have bad := congrFun (u j posj eq) p
    simp [j] at bad
  · intro hits j _ eq
    funext p
    by_contra ne
    obtain ⟨a,mem,nz,v⟩ := hits p
    exact (agree_iff A S h j).mp eq p ne ⟨a,mem,nz,lt_of_le_of_lt (min_le_left _ _) v⟩

theorem determines_all_iff :
    (∀ i j, Positive i → Positive j → Agree A S i j → i = j) ↔
    ∀ p n, Reaches S p n := by
  constructor
  · intro u p n
    have pos : Positive (fun _ => n+1) := fun _ => Nat.succ_pos n
    obtain ⟨a,mem,nz,v⟩ := (unique_iff A S _ pos).mp (fun j => u _ j pos) p
    exact ⟨a,mem,nz,lt_trans (Nat.lt_succ_self n) v⟩
  · intro b i j hi hj agree
    exact (unique_iff A S i hi).mpr (fun p => b p (i p)) j hj agree

/-- A chain through unrelated systems cannot hide a change of depth. -/
theorem depth_link {B : ArithmeticGaussianGeometry}
    (c : Comparison.Linked (deep A h) (deep B k)) : h = k := by
  funext p
  let : Fact p.val.Prime := ⟨p.2⟩
  let n := max (h p) (k p)
  let q : ℤ := ↑(p.val ^ n)
  have nz : q ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero _ p.2.ne_zero)
  have v : padicValInt p q = n := padicValInt.of_nat.trans (Nat.multiplicity_prime_pow _)
  have e := Comparison.invariant (fun X => readings X p q)
    (fun m => readings_forced (m p) q) c
  change readings (deep A h) p q = readings (deep B k) p q at e
  rw [depth_formula A h p q nz, depth_formula B k p q nz, v,
    min_eq_right (le_max_left _ _), min_eq_right (le_max_right _ _)] at e
  exact Nat.cast_injective (R := ℝ≥0∞) (Prod.mk.inj e).1

open scoped Classical in
open Cardinal in

/-- Count the compatible positive depth profiles for a fixed panel and starting profile.
At a place unseen above the starting depth, every further increase stays invisible. -/
theorem fibre_cardinal (A : ArithmeticGaussianGeometry) (S : Tests) (h : Depth) (pos : Positive h) :
    let D := {p : Nat.Primes // ¬ Reaches S p (h p)}
    #{k : Depth // Positive k ∧ Agree A S h k} =
      if IsEmpty D then 1 else if Finite D then ℵ₀ else 𝔠 := by
  intro D
  let F := {k : Depth // Positive k ∧ Agree A S h k}
  have forced (k : F) (p : Nat.Primes) (hit : Reaches S p (h p)) : h p = k.val p := by
    by_contra ne
    obtain ⟨a, ha, nz, v⟩ := hit
    exact ((agree_iff A S h k.val).mp k.property.2 p ne)
      ⟨a, ha, nz, lt_of_le_of_lt (min_le_left _ _) v⟩
  let read : F → D → ℕ := fun k p => k.val p.val
  have read_inj : Function.Injective read := by
    intro j k eq
    refine Subtype.ext (funext fun p => ?_)
    by_cases hit : Reaches S p (h p)
    · exact (forced j p hit).symm.trans (forced k p hit)
    · exact congrFun eq ⟨p, hit⟩
  let extend (u : D → ℕ) (p : Nat.Primes) :=
    h p + if miss : ¬ Reaches S p (h p) then u ⟨p, miss⟩ else 0
  have bigger (u : D → ℕ) (p : Nat.Primes) : h p ≤ extend u p := Nat.le_add_right _ _
  have good (u : D → ℕ) : Positive (extend u) ∧ Agree A S h (extend u) := by
    refine ⟨fun p => lt_of_lt_of_le (pos p) (bigger u p), (agree_iff _ _ _ _).mpr ?_⟩
    intro p ne
    rw [min_eq_left (bigger u p)]
    intro hit
    exact ne (by simp [extend, hit])
  let add : (D → ℕ) → F := fun u => ⟨extend u, good u⟩
  have add_inj : Function.Injective add := by
    intro u v eq
    funext p
    have same : extend u p.val = extend v p.val := congrFun (congrArg Subtype.val eq) p.val
    simpa [extend, p.property] using same
  have size : #F = #(D → ℕ) := le_antisymm (mk_le_of_injective read_inj) (mk_le_of_injective add_inj)
  rw [size]
  split
  · exact mk_eq_one _
  next hne =>
    let : Nonempty D := not_isEmpty_iff.mp hne
    split
    · exact mk_eq_aleph0 _
    next hf =>
      let : Infinite D := not_finite_iff_infinite.mp hf
      simp only [mk_arrow, mk_nat, mk_eq_aleph0 D, lift_aleph0, aleph0_power_aleph0]

end DepthTest

namespace Threshold

/-! A threshold selects a product of residue fields. The ring isomorphism need not
carry labels. The argument applies to an empty or infinite set of places as well. -/

open scoped Classical
abbrev Places := Set Nat.Primes
abbrev Product (s : Places) := (i : s) → ZMod i.val.val
variable {s t : Places}
local instance (i : Nat.Primes) : Fact i.val.Prime := ⟨i.2⟩

theorem detects (s : Places) (p : Nat.Primes) :
    ¬ IsUnit (p.val : Product s) ↔ p ∈ s := by
  rw [Pi.isUnit_iff]
  constructor
  · intro k
    by_contra h
    apply k
    intro i
    rw [Pi.natCast_apply, isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff,
      Nat.prime_dvd_prime_iff_eq i.val.2 p.2]
    exact fun e => h ((Subtype.ext e : i.val = p) ▸ i.2)
  · intro h k
    have b := k ⟨p,h⟩
    simp [Pi.natCast_apply] at b

theorem supports (f : Product s →+* Product t) : t ⊆ s := by
  intro p h
  apply (detects s p).mp
  intro v
  exact (detects t p).mpr h (by simpa using v.map f)

def projection (h : t ⊆ s) : Product s →+* Product t :=
  RingHom.pi (fun j => Pi.evalRingHom (fun i : s => ZMod i.val.val) ⟨j.val,h j.2⟩)

theorem divisible (i : s) (x : Product s) (h : x i = 0) :
    ∃ y : Product s, x = i.val.val * y := by
  refine ⟨fun j => x j / (i.val.val : ZMod j.val.val), ?_⟩
  funext j
  rw [Pi.mul_apply, Pi.natCast_apply]
  by_cases k : j = i
  · subst j
    simp [h]
  · have nz : (i.val.val : ZMod j.val.val) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq j.val.2 i.val.2]
      exact fun e => k (Subtype.ext (Subtype.ext e))
    exact (mul_div_cancel₀ _ nz).symm

theorem unique (h : t ⊆ s) (f : Product s →+* Product t) : f = projection h := by
  apply RingHom.ext
  intro x
  funext j
  let i : s := ⟨j.val,h j.2⟩
  let n := (x i).val
  have k : (x - (n : Product s)) i = 0 := by
    rw [Pi.sub_apply, Pi.natCast_apply, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨y,e⟩ := divisible i _ k
  have l := congrArg (fun a : Product s => f a j) e
  change f (x-(n:Product s)) j = f ((j.val.val : Product s) * y) j at l
  rw [map_sub, map_natCast, map_mul, map_natCast, Pi.sub_apply, Pi.mul_apply,
    Pi.natCast_apply, Pi.natCast_apply, ZMod.natCast_self, zero_mul, sub_eq_zero] at l
  change f x j = x i
  exact l.trans (ZMod.natCast_zmod_val _)

theorem maps_iff : (∃! _f : Product s →+* Product t, True) ↔ t ⊆ s :=
  ⟨fun ⟨f,_⟩ => supports f, fun h => ⟨projection h,trivial,fun f _ => unique h f⟩⟩

theorem iso_iff : Nonempty (Product s ≃+* Product t) ↔ s = t := by
  constructor
  · rintro ⟨f⟩
    exact Set.Subset.antisymm (supports f.symm.toRingHom) (supports f.toRingHom)
  · rintro rfl
    exact ⟨RingEquiv.refl _⟩

abbrev Reading := Nat.Primes → ℝ≥0∞
def selected (a : Reading) (q : ℚ) : Places := {p | ((q:ℝ).toNNReal : ℝ≥0∞) < a p}
abbrev RingAt (a : Reading) (q : ℚ) := Product (selected a q)
def Same (a b : Reading) := ∀ q : ℚ, 0 ≤ q → Nonempty (RingAt a q ≃+* RingAt b q)

theorem order (a b : Reading) :
    (∀ q : ℚ, 0 ≤ q → ∃! _f : RingAt a q →+* RingAt b q, True) ↔ b ≤ a := by
  constructor
  · intro k p
    by_contra! e
    obtain ⟨q,z,l,r⟩ := ENNReal.lt_iff_exists_rat_btwn.mp e
    exact lt_asymm l ((maps_iff.mp (k q z)) (show p ∈ selected b q from r))
  · exact fun h q _ => maps_iff.mpr (fun p ht => lt_of_lt_of_le ht (h p))

theorem reconstruct (a b : Reading) : Same a b ↔ a = b := by
  constructor
  · intro k
    have t (q : ℚ) (h : 0 ≤ q) := iso_iff.mp (k q h)
    exact le_antisymm ((order b a).mp (fun q h => maps_iff.mpr (t q h).le))
      ((order a b).mp (fun q h => maps_iff.mpr (t q h).ge))
  · rintro rfl q _
    exact ⟨RingEquiv.refl _⟩

def bits (s : Places) : Profile := fun p => if p ∈ s then full p else clear p

theorem realizes (s : Places) :
    Verified (realize Ω (bits s)) ∧ selected (amount (realize Ω (bits s))) 0 = s := by
  refine ⟨realized _ verified _,?_⟩
  ext p
  change (((0:ℚ):ℝ).toNNReal : ℝ≥0∞) < amount (realize Ω (bits s)) p ↔ p ∈ s
  rw [measured]
  by_cases e : p ∈ s <;> simp [bits,e,clear,full]

theorem distinguishes (s t : Places) :
    Nonempty (RingAt (amount (realize Ω (bits s))) 0 ≃+*
      RingAt (amount (realize Ω (bits t))) 0) ↔ s = t := by
  rw [iso_iff,(realizes s).2,(realizes t).2]

/-- Even both entire threshold records, together with arbitrary finite panels
at every prime, leave pairwise unlinked verified realizations. -/
theorem insufficient (L : Panel) (s t : Construction.Mask) (d : s ≠ t) :
    Verified (hidden Ω L s) ∧ Verified (hidden Ω L t) ∧
    Same (amount (hidden Ω L s)) (amount (hidden Ω L t)) ∧
    Same (width (hidden Ω L s)) (width (hidden Ω L t)) ∧
    DepthTest.Agree Ω (fun p => ↑(L p)) (depths L s) (depths L t) ∧
    ¬ Comparison.Linked (hidden Ω L s) (hidden Ω L t) := by
  have eq (p : Nat.Primes) := hidden_agreement Ω L s t p (p.val : ℤ)
    (Int.natCast_ne_zero.mpr p.2.ne_zero) (.inr ⟨p,rfl⟩)
  refine ⟨(deep_verified Ω _ verified).1, (deep_verified Ω _ verified).1,
    (reconstruct _ _).mpr (funext fun p => congrArg Prod.fst (eq p)),
    (reconstruct _ _).mpr (funext fun p => congrArg Prod.snd (eq p)),
    fun p a mem nz => hidden_agreement Ω L s t p a nz (.inl mem), ?_⟩
  intro c
  have e := DepthTest.depth_link Ω (depths L s) (depths L t) (B := Ω) c
  apply d
  funext p
  have b := Nat.add_left_cancel (congrFun e p)
  change (s p).toNat = (t p).toNat at b
  cases u : s p <;> cases v : t p <;> simp_all

/-- The four supports in the strict lower-cut diagram, including its empty end. -/
theorem diagram :
    let a : Reading := fun p => ENNReal.ofReal
      (if p.val = 2 then 1/4 else if p.val = 3 then 5/8 else if p.val = 5 then 1 else 0)
    selected a 0 = {p | p.val = 2 ∨ p.val = 3 ∨ p.val = 5} ∧
    selected a (1/4) = {p | p.val = 3 ∨ p.val = 5} ∧
    selected a (5/8) = {p | p.val = 5} ∧ selected a 1 = ∅ := by
  intro a
  have mem (q : ℚ) (hq : 0 ≤ q) (p : Nat.Primes) :
      p ∈ selected a q ↔ (q : ℝ) <
        (if p.val = 2 then 1/4 else if p.val = 3 then 5/8 else if p.val = 5 then 1 else 0) := by
    change ENNReal.ofReal (q : ℝ) < ENNReal.ofReal _ ↔ _
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by exact_mod_cast hq)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext p <;> rw [mem _ (by norm_num)] <;>
    by_cases e : p.val = 2 <;> by_cases f : p.val = 3 <;> by_cases g : p.val = 5 <;>
      norm_num [e,f,g]

end Threshold

namespace Comparison
variable {A B : ArithmeticGaussianGeometry}

/-- A zigzag at just one prime already preserves both readings for every scalar. -/
theorem chain_at {p : Nat.Primes} (q : ℤ)
    (c : Relation.EqvGen (fun X Y => MeasuredAt X Y p) A B) :
    readings A p q = readings B p q := by
  induction c with
  | rel _ _ m => exact readings_forced m q
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

/-- The obstruction in both profile families is already local at any differing prime. -/
theorem fixed_prime (A B : ArithmeticGaussianGeometry) {p : Nat.Primes}
    {r s : Profile} (d : r p ≠ s p) :
    ¬ Relation.EqvGen (fun X Y => MeasuredAt X Y p) (realize A r) (realize B s) ∧
    ¬ Relation.EqvGen (fun X Y => MeasuredAt X Y p) (regularModel A r) (regularModel B s) := by
  constructor
  · intro c
    have eq : amount (realize A r) p = amount (realize B s) p :=
      congrArg Prod.fst (chain_at (p.val : ℤ) c)
    rw [measured A p r, measured B p s] at eq
    exact d (Subtype.ext ((ENNReal.ofReal_eq_ofReal_iff (r p).2.1 (s p).2.1).mp eq))
  · intro c
    have eq : width (regularModel A r) p = width (regularModel B s) p :=
      congrArg Prod.snd (chain_at (p.val : ℤ) c)
    rw [(widths A p r).2, (widths B p s).2] at eq
    have e := (ENNReal.add_right_inj ENNReal.one_ne_top).mp eq
    exact d (Subtype.ext ((ENNReal.ofReal_eq_ofReal_iff (r p).2.1 (s p).2.1).mp e))

end Comparison

#print axioms Family.before
#print axioms Family.after
#print axioms Family.old
#print axioms Comparison.Linked
#print axioms Comparison.Maps
#print axioms DepthTest.Tests
#print axioms DepthTest.Positive
#print axioms DepthTest.Agree
#print axioms DepthTest.Reaches
#print axioms Threshold.Places
#print axioms Threshold.Product
#print axioms Threshold.projection
#print axioms Threshold.Reading
#print axioms Threshold.selected
#print axioms Threshold.RingAt
#print axioms Threshold.Same
#print axioms Threshold.bits
#print axioms Window.pre
#print axioms Window.pullPair
#print axioms Family.pull
#print axioms Family.same
#print axioms Family.inner
#print axioms Family.send
#print axioms Family.order
#print axioms Family.onto
#print axioms Family.coreIso
#print axioms Family.cost
#print axioms Family.lattice
#print axioms Family.marked
#print axioms Family.scale
#print axioms Family.linear
#print axioms Family.pullback
#print axioms Family.direct
#print axioms Family.motion
#print axioms generated_iff
#print axioms Threshold.detects
#print axioms Threshold.supports
#print axioms Threshold.divisible
#print axioms Threshold.unique
#print axioms Threshold.maps_iff
#print axioms Threshold.iso_iff
#print axioms Threshold.order
#print axioms Threshold.reconstruct
#print axioms Threshold.realizes
#print axioms Threshold.distinguishes
#print axioms Threshold.insufficient
#print axioms Threshold.diagram

#print axioms Comparison.chain_at
#print axioms Comparison.fixed_prime
#print axioms Comparison.invariant
#print axioms Comparison.regular_link
#print axioms Comparison.kernel_link
#print axioms Comparison.no_common
#print axioms Comparison.regular_obstruction
#print axioms DepthTest.agree_iff
#print axioms DepthTest.unique_iff
#print axioms DepthTest.determines_all_iff
#print axioms DepthTest.depth_link
#print axioms DepthTest.fibre_cardinal

end AbsoluteShtuka.Profiles

