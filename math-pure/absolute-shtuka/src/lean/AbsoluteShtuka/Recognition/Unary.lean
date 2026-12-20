module

public import AbsoluteShtuka.Realization.OmegaPrime

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Recognition
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem Filter Topology
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
abbrev Space (R : Type) [CommRing R] := CompleteMeasuredSubmoduleSystem.{0} R
abbrev SubAt {R : Type} [CommRing R] (M : Space R) (i : Type) := M.toSubmoduleSystem.Sub i
variable {R : Type} [CommRing R] {M N : Space R} {i j : Type} [Fintype i] [Fintype j]
def Goes (M : Space R) (x : ℕ → SubAt M i) (a : SubAt M i) : Prop :=
  Tendsto (fun n => M.rel (x n) a + M.rel a (x n)) atTop (𝓝 0)

structure Pair (M N : Space R) where
  link : ∀ {i} [Fintype i], SubAt M i → SubAt N i → Prop
  zero : ∀ i [Fintype i], link (i:=i) ⊥ ⊥
  top : ∀ i [Fintype i], link (i:=i) ⊤ ⊤
  meet : ∀ {i} [Fintype i] {x y : SubAt M i} {u v}, link x u → link y v → link (x ⊓ y) (u ⊓ v)
  join : ∀ {i} [Fintype i] {x y : SubAt M i} {u v}, link x u → link y v → link (x ⊔ y) (u ⊔ v)
  map : ∀ {i j} [Fintype i] [Fintype j] (t : Matrix j i R) {x u}, link x u → link (x.map t) (u.map t)
  pre : ∀ {i j} [Fintype i] [Fintype j] (t : Matrix j i R) {x u}, link x u → link (x.comap t) (u.comap t)
  sum : ∀ {i j} [Fintype i] [Fintype j] {x : SubAt M i} {y : SubAt M j} {u v},
    link x u → link y v → link (x.directSum y) (u.directSum v)
  lim : ∀ {i} [Fintype i] {x : ℕ → SubAt M i} {u a b}, (∀ n, link (x n) (u n)) →
    Goes M x a → Goes N u b → link a b

theorem divide (M : Space R) {x y : SubAt M i} (l : y ≤ x) (t : Matrix j i R) :
    M.rel x y = M.rel (x.map t) (y.map t) +
      M.rel (x ⊓ (⊥ : SubAt M j).comap t) (y ⊓ (⊥ : SubAt M j).comap t) := by
  let k := (⊥ : SubAt M j).comap t
  have q : x ⊓ (y ⊔ k) = (x ⊓ k) ⊔ y := by
    apply Subtype.ext
    simp only [Sub.sub_matrix_eq,Sub.coe_sup_subspace]
    rw [inf_comm, sup_inf_assoc_of_le _ (Sub.iff_iff_const.mp l), inf_comm, sup_comm]
  rw [M.rel_map_comap,Sub.algebra_map_eq_i,← M.rel_inf x (y ⊔ k),q,
    M.rel_add (show y ≤ (x ⊓ k) ⊔ y from le_sup_right) (sup_le inf_le_left l),
    M.rel_identity]
  have h : (x ⊓ k) ⊓ (y ⊓ k) = (x ⊓ k) ⊓ y := by
    rw [← inf_assoc,inf_eq_left.mpr (inf_le_left.trans inf_le_right)]
  change _ = _ + M.rel (x ⊓ k) (y ⊓ k)
  rw [← M.rel_inf (x ⊓ k) (y ⊓ k), h, M.rel_inf]

def Supported (M : Space R) (x : SubAt M i) (s : Finset i) :=
  ∀ z ∈ x.val, ∀ k ∉ s, z k = 0
theorem base {x : SubAt M i} (a : Supported M x ∅) : x = ⊥ :=
  bot_unique fun z hz => Sub.sub_iff_s_identity.mpr <| funext fun k => a z hz k (by simp)
def row (R : Type) [CommRing R] (a : i) := selImpl R (fun _ : Unit => a)
theorem drop {x : SubAt M i} {a : i} {s : Finset i} [DecidableEq i]
    (h : Supported M x (insert a s)) :
    Supported M (x ⊓ (⊥ : SubAt M Unit).comap (row R a)) s := by
  intro z hz k hk
  by_cases e : k = a
  · subst k
    have v := Sub.sub_iff_s_identity.mp (Sub.submodule_system_iff_arithmetic_action.mp hz.2)
    rw [row,arithmetic_action_identity_set_like] at v
    exact congrFun v ()
  · exact h z hz.1 k (by simp [e,hk])

namespace Pair
variable (P : Pair M N)
def Unary : Prop := ∀ {x y : SubAt M Unit} {u v}, P.link x u → P.link y v →
  ∀ q : ℚ, 0 ≤ q → (M.rel x y < ((q : ℝ).toNNReal : ℝ≥0∞) ↔ N.rel u v < ((q : ℝ).toNNReal : ℝ≥0∞))

theorem scalar (h : P.Unary) {x y : SubAt M Unit} {u v} (a : P.link x u) (b : P.link y v) :
    M.rel x y = N.rel u v := by
  rcases lt_trichotomy (M.rel x y) (N.rel u v) with e|e|e
  · obtain ⟨q,q0,l,k⟩ := ENNReal.lt_iff_exists_rat_btwn.mp e
    exact (not_lt_of_ge k.le ((h a b q q0).mp l)).elim
  · exact e
  · obtain ⟨q,q0,l,k⟩ := ENNReal.lt_iff_exists_rat_btwn.mp e
    exact (not_lt_of_ge k.le ((h a b q q0).mpr l)).elim

theorem comparable (h : P.Unary) [DecidableEq i] (s : Finset i) :
    ∀ {x y : SubAt M i} {u v}, P.link x u → P.link y v → y ≤ x → v ≤ u →
      Supported M x s → Supported N u s → M.rel x y = N.rel u v := by
  induction s using Finset.induction_on with
  | empty =>
    intro x y u v _ _ _ _ hx hu
    rw [M.rel_eq_zero_of_le ((base hx).le.trans bot_le),N.rel_eq_zero_of_le ((base hu).le.trans bot_le)]
  | @insert a s _ ih =>
    intro x y u v hx hy l k x0 u0
    let t := row R a
    rw [divide M l t,divide N k t,P.scalar h (P.map t hx) (P.map t hy)]
    exact congrArg (_ + ·) (ih (P.meet hx (P.pre t (P.zero Unit)))
      (P.meet hy (P.pre t (P.zero Unit))) (inf_le_inf_right _ l) (inf_le_inf_right _ k)
      (drop x0) (drop u0))

theorem index (h : P.Unary) {x y : SubAt M i} {u v} (a : P.link x u) (b : P.link y v) :
    M.rel x y = N.rel u v := by
  classical
  rw [← M.rel_inf x y,← N.rel_inf u v]
  exact P.comparable h Finset.univ a (P.meet a b) inf_le_left inf_le_left
    (by simp [Supported]) (by simp [Supported])
#print axioms divide
#print axioms scalar
#print axioms index
end Pair
end AbsoluteShtuka.Recognition
