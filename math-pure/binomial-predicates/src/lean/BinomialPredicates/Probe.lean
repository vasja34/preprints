module
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace BinomialPredicates

/-! ### Part 1: Adaptive decision trees and small-support query limits (`Probe`) -/

def Decodes {X Y Z : Type*} (o : X → Y) (t : X → Z) : Prop :=
  ∃ d : Y → Z, ∀ x, d (o x) = t x

def OnFibers {X Y Z : Type*} (o : X → Y) (t : X → Z) : Prop :=
  ∀ x y, o x = o y → t x = t y

theorem decoder_iff {X Y Z : Type*} [Nonempty Z] (o : X → Y) (t : X → Z) :
    Decodes o t ↔ OnFibers o t := by
  constructor
  · rintro ⟨d, hd⟩ x y h
    exact (hd x).symm.trans ((congrArg d h).trans (hd y))
  · intro h
    classical
    have witness (z : Y) : ∃ r : Z, ∀ x, o x = z → r = t x := by
      by_cases hit : ∃ x, o x = z
      · obtain ⟨a, ha⟩ := hit
        exact ⟨t a, fun x hx => h a x (ha.trans hx.symm)⟩
      · exact ⟨Classical.choice (inferInstance : Nonempty Z),
          fun x hx => False.elim (hit ⟨x, hx⟩)⟩
    exact ⟨fun z => Classical.choose (witness z),
           fun x => Classical.choose_spec (witness (o x)) x rfl⟩

inductive QueryTree (I Y Z : Type*) where
  | stop : Z → QueryTree I Y Z
  | ask : I → (Y → QueryTree I Y Z) → QueryTree I Y Z

def QueryTree.run {I Y Z : Type*} (r : I → Y) : QueryTree I Y Z → Z
  | .stop z => z
  | .ask i next => (next (r i)).run r

theorem tree_adaptive_congr {I Y Z : Type*} {r s : I → Y} (h : ∀ i, r i = s i)
    (p : QueryTree I Y Z) : p.run r = p.run s := by
  induction p with
  | stop z => rfl
  | ask i next ih => simp only [QueryTree.run, h i]; exact ih _

def walkMoves {I X : Type*} (s : I → X → X) : List I → X → X
  | [], x => x
  | i :: rest, x => walkMoves s rest (s i x)

def observeMoves {I X Y : Type*} (s : I → X → X) (o : X → Y) (x : X) (w : List I) : Y :=
  o (walkMoves s w x)

theorem path_trees_iff {I X Y : Type*} (s : I → X → X) (o : X → Y) (x y : X) :
    (∀ p : QueryTree (List I) Y Y, p.run (observeMoves s o x) = p.run (observeMoves s o y)) ↔
      ∀ w, o (walkMoves s w x) = o (walkMoves s w y) := by
  constructor
  · intro h w
    exact h (.ask w .stop)
  · intro h p
    exact tree_adaptive_congr h p

theorem generators_on_fibers_iff {I X Y : Type*} (s : I → X → X) (o : X → Y) :
    OnFibers o (observeMoves s o) ↔ ∀ i, OnFibers o (fun x => o (s i x)) := by
  constructor
  · intro h i x y e
    exact congrFun (h x y e) [i]
  · intro h x y e
    funext w
    unfold observeMoves
    induction w generalizing x y with
    | nil => exact e
    | cons i rest ih => exact ih (s i x) (s i y) (h i x y e)

def QueryTree.depth {I Z : Type*} : QueryTree I Bool Z → ℕ
  | .stop _ => 0
  | .ask _ k => max (k false).depth (k true).depth + 1

def QueryTree.leaves {I Z : Type*} : QueryTree I Bool Z → List Z
  | .stop z => [z]
  | .ask _ k => (k false).leaves ++ (k true).leaves

theorem query_tree_leaf_output {I Z : Type*} (r : I → Bool) (p : QueryTree I Bool Z) :
    p.run r ∈ p.leaves := by
  induction p with
  | stop z => exact List.mem_cons.mpr (.inl rfl)
  | ask i k ih =>
    rw [QueryTree.run, QueryTree.leaves, List.mem_append]
    cases r i with
    | false => exact .inl (ih false)
    | true => exact .inr (ih true)

theorem query_tree_leaf_bound {I Z : Type*} {b : ℕ} (p : QueryTree I Bool Z) (ht : p.depth ≤ b) :
    p.leaves.length ≤ 2 ^ b := by
  induction p generalizing b with
  | stop z =>
    change 1 ≤ 2 ^ b
    exact Nat.one_le_two_pow
  | ask i k ih =>
    rw [QueryTree.depth] at ht
    have hf := Nat.le_max_left (k false).depth (k true).depth
    have hg := Nat.le_max_right (k false).depth (k true).depth
    cases b with
    | zero => omega
    | succ b =>
      have h0 := ih false (le_trans hf (Nat.le_of_succ_le_succ ht))
      have h1 := ih true (le_trans hg (Nat.le_of_succ_le_succ ht))
      rw [QueryTree.leaves, List.length_append, Nat.pow_succ]
      omega

def partialCover {I X : Type*} (W : I → List X) : ℕ → QueryTree I Bool X → List X
  | 0, p => p.leaves
  | _ + 1, .stop z => [z]
  | a + 1, .ask i k => W i ++ partialCover W a (k false)

theorem partial_cover_length {I X : Type*} {a b s : ℕ} (W : I → List X)
    (hs : ∀ i, (W i).length ≤ s) (p : QueryTree I Bool X) (ht : p.depth ≤ a + b) :
    (partialCover W a p).length ≤ a * s + 2 ^ b := by
  induction a generalizing p with
  | zero =>
    rw [partialCover, Nat.zero_mul, Nat.zero_add]
    rw [Nat.zero_add] at ht
    exact query_tree_leaf_bound p ht
  | succ a ih =>
    cases p with
    | stop z =>
      rw [partialCover, List.length_singleton]
      have hp : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      omega
    | ask i k =>
      rw [QueryTree.depth, Nat.succ_add] at ht
      have hn : (k false).depth ≤ a + b := le_trans
        (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ ht)
      have h := ih (k false) hn
      have hw := hs i
      rw [partialCover, List.length_append, Nat.succ_mul]
      omega

theorem partial_cover_mem {I X : Type*} (W : I → List X) (r : X → I → Bool)
    (outside : ∀ x i, x ∉ W i → r x i = false)
    (a : ℕ) (p : QueryTree I Bool X) (x : X) (win : p.run (r x) = x) :
    x ∈ partialCover W a p := by
  induction a generalizing p with
  | zero =>
    rw [partialCover]
    have hx := query_tree_leaf_output (r x) p
    rwa [win] at hx
  | succ a ih =>
    cases p with
    | stop z => exact List.mem_cons.mpr (.inl win.symm)
    | ask i k =>
      rw [partialCover, List.mem_append]
      classical
      by_cases hx : x ∈ W i
      · exact .inl hx
      · rw [QueryTree.run, outside x i hx] at win
        exact .inr (ih _ win)

theorem filter_subset_length {X : Type*} [DecidableEq X] {xs ys : List X}
    (hnd : xs.Nodup) (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hnd
    have hy : x ∈ ys := hsub (List.mem_cons.mpr (.inl rfl))
    have hs : xs ⊆ ys.erase x := by
      intro z hz
      have ne : z ≠ x := fun h => hx (h ▸ hz)
      exact (List.mem_erase_of_ne ne).mpr (hsub (List.mem_cons.mpr (.inr hz)))
    have hlen := ih hd hs
    rw [List.length_erase_of_mem hy] at hlen
    have hpos := List.length_pos_of_mem hy
    rw [List.length_cons]
    omega

/-- Small-support adaptive query bound (Katona core): a binary tree of depth `≤ a + b`
    whose queries return `true` on at most `s` states resolves at most `a * s + 2^b` states. -/
theorem probe_weighted_bound {I X : Type*} [DecidableEq X] {a b s : ℕ}
    (W : I → List X) (hs : ∀ i, (W i).length ≤ s) (r : X → I → Bool)
    (outside : ∀ x i, x ∉ W i → r x i = false)
    (p : QueryTree I Bool X) (ht : p.depth ≤ a + b) (xs : List X) (hd : xs.Nodup) :
    (xs.filter (fun x => decide (p.run (r x) = x))).length ≤ a * s + 2 ^ b := by
  apply le_trans _ (partial_cover_length W hs p ht)
  apply filter_subset_length (hd.sublist (List.filter_sublist))
  intro x hx
  exact partial_cover_mem W r outside a p x (of_decide_eq_true (List.mem_filter.mp hx).2)

/-! ### Part 2: Bit-machine simulation transfer and hidden-fibre non-acceleration (`Charge`) -/

abbrev CostBound := ℕ → ℕ

inductive PolyBound : CostBound → Prop where
  | const (c : ℕ) : PolyBound (fun _ => c)
  | var : PolyBound (fun n => n)
  | add {f g : CostBound} : PolyBound f → PolyBound g → PolyBound (fun n => f n + g n)
  | mul {f g : CostBound} : PolyBound f → PolyBound g → PolyBound (fun n => f n * g n)

theorem poly_bound_mono {f : CostBound} (hf : PolyBound f) {a b : ℕ} (hab : a ≤ b) : f a ≤ f b := by
  induction hf with
  | const => exact le_rfl
  | var => exact hab
  | add _ _ ih ig => exact Nat.add_le_add ih ig
  | mul _ _ ih ig => exact Nat.mul_le_mul ih ig

theorem poly_bound_subst {f g : CostBound} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f (g n)) := by
  induction hf with
  | const c => exact .const c
  | var => exact hg
  | add _ _ ih ig => exact .add ih ig
  | mul _ _ ih ig => exact .mul ih ig

structure MachineModel (X Y : Type) where
  valid : Y → Prop
  size : Y → ℕ
  tick : Y → Y
  halted : Y → Prop
  stays : ∀ y, halted y → tick y = y
  writes : ∀ y, size (tick y) ≤ size y + 1
  init : Y → X
  step : X → X
  done : X → Prop
  width : X → ℕ
  answer : X → Y
  link : X → Y → Prop

def iterStep {Y : Type} (tick : Y → Y) : ℕ → Y → Y
  | 0, y => y
  | n + 1, y => iterStep tick n (tick y)

theorem iter_step_add {Y : Type} (f : Y → Y) (a b : ℕ) (y : Y) :
    iterStep f (a + b) y = iterStep f b (iterStep f a y) := by
  induction a generalizing y with
  | zero => simp only [Nat.zero_add, iterStep]
  | succ a ih => rw [Nat.succ_add, iterStep, iterStep, ih]

theorem iter_at_rest {X Y : Type} {M : MachineModel X Y} {y : Y}
    (h : M.halted y) (t : ℕ) : iterStep M.tick t y = y := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [iterStep, M.stays y h, ih]

theorem iter_padding {X Y : Type} {M : MachineModel X Y} {y z : Y} {t b : ℕ}
    (h : iterStep M.tick t y = z) (stop : M.halted z) (le : t ≤ b) :
    iterStep M.tick b y = z := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [iter_step_add, h, iter_at_rest stop]

theorem visible_projection_bound {Y : Type} (f : Y → Y) (height : Y → ℕ)
    (unitStep : ∀ y, height (f y) ≤ height y + 1) (y : Y) (t : ℕ) :
    height (iterStep f t y) ≤ height y + t := by
  induction t generalizing y with
  | zero => exact le_rfl
  | succ t ih =>
    rw [iterStep]
    have h := ih (f y)
    have g := unitStep y
    omega

def unitWalk {X : Type} (s : ℕ × X) : ℕ × X := (s.1 + 1, s.2)

theorem unit_walk_eq {X : Type} (n : ℕ) (a : X) (t : ℕ) :
    iterStep unitWalk t (n, a) = (n + t, a) := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [iterStep, unitWalk, ih]
    congr 1
    omega

/-- Hidden fibres cannot accelerate a unit-speed visible coordinate. -/
theorem charge_exact_distance {X : Type} (a : X) (m : ℕ) :
    (∀ s : ℕ × X, (unitWalk s).1 ≤ s.1 + 1) ∧
    iterStep unitWalk m (0, a) = (m, a) ∧
    ∀ f : ℕ × X → ℕ × X, (∀ s, (f s).1 ≤ s.1 + 1) →
      ∀ t, (iterStep f t (0, a)).1 = m → m ≤ t := by
  refine ⟨fun _ => le_rfl, ?_, ?_⟩
  · rw [unit_walk_eq, Nat.zero_add]
  · intro f cap t eq
    have bound := visible_projection_bound f Prod.fst cap (0, a) t
    simpa only [eq, Nat.zero_add] using bound

inductive AbstractTrace {X Y : Type} (M : MachineModel X Y) (s : ℕ) : X → ℕ → X → Prop where
  | stop {x : X} (h : M.width x ≤ s) (done : M.done x) : AbstractTrace M s x 0 x
  | more {x z : X} {t : ℕ} (h : M.width x ≤ s) (go : ¬ M.done x)
      (tail : AbstractTrace M s (M.step x) t z) : AbstractTrace M s x (t + 1) z

structure LocalSimulation {X Y : Type} (M : MachineModel X Y) (P C D : CostBound) : Prop where
  start : ∀ y, M.valid y → ∃ k, k ≤ P (M.size y) ∧
      M.link (M.init y) (iterStep M.tick k y)
  advance : ∀ x y, M.link x y → ¬ M.done x → ∃ k, k ≤ C (M.width x) ∧
      M.link (M.step x) (iterStep M.tick k y)
  finish : ∀ x y, M.link x y → M.done x → ∃ k, k ≤ D (M.width x) ∧
      iterStep M.tick k y = M.answer x ∧ M.halted (M.answer x)

def simBudget (P C D T W : CostBound) (n : ℕ) : ℕ :=
  P n + (T n * C (W n) + D (W n))

theorem sim_budget_poly {P C D T W : CostBound}
    (hp : PolyBound P) (hc : PolyBound C) (hd : PolyBound D)
    (ht : PolyBound T) (hw : PolyBound W) : PolyBound (simBudget P C D T W) :=
  .add hp (.add (.mul ht (poly_bound_subst hc hw)) (poly_bound_subst hd hw))

theorem sim_trajectory {X Y : Type} {M : MachineModel X Y} {P C D : CostBound}
    (loc : LocalSimulation M P C D) (hc : PolyBound C) (hd : PolyBound D)
    {x z : X} {s t : ℕ} (path : AbstractTrace M s x t z) {y : Y} (match₀ : M.link x y) :
    ∃ k, k ≤ t * C s + D s ∧ iterStep M.tick k y = M.answer z ∧ M.halted (M.answer z) := by
  induction path generalizing y with
  | stop h done =>
    obtain ⟨k, hk, eq, fin⟩ := loc.finish _ _ match₀ done
    refine ⟨k, ?_, eq, fin⟩
    rw [Nat.zero_mul, Nat.zero_add]
    exact le_trans hk (poly_bound_mono hd h)
  | more h go _ ih =>
    obtain ⟨i, hi, hlink⟩ := loc.advance _ _ match₀ go
    obtain ⟨k, hk, eq, fin⟩ := ih hlink
    refine ⟨i + k, ?_, ?_, fin⟩
    · have hi' := le_trans hi (poly_bound_mono hc h)
      rw [Nat.succ_mul]
      omega
    · rw [iter_step_add, eq]

/-- Polynomial time and space transfer from local simulation bounds `(P, C, D, T, W)`. -/
theorem charge_simulate {X Y : Type} {M : MachineModel X Y} {P C D T W : CostBound}
    (loc : LocalSimulation M P C D)
    (hp : PolyBound P) (hc : PolyBound C) (hd : PolyBound D)
    (ht : PolyBound T) (hw : PolyBound W)
    (goal : Y → Y)
    (solves : ∀ y, M.valid y → ∃ t z,
      t ≤ T (M.size y) ∧ AbstractTrace M (W (M.size y)) (M.init y) t z ∧ M.answer z = goal y) :
    ∃ B : CostBound, PolyBound B ∧ PolyBound (fun n => n + B n) ∧ ∀ y, M.valid y →
      iterStep M.tick (B (M.size y)) y = goal y ∧ M.halted (goal y) ∧
      ∀ j, M.size (iterStep M.tick j y) ≤ M.size y + B (M.size y) := by
  have hb := sim_budget_poly hp hc hd ht hw
  refine ⟨simBudget P C D T W, hb, .add .var hb, ?_⟩
  intro y valid
  obtain ⟨t, z, ht', path, ans⟩ := solves y valid
  obtain ⟨i, hi, hlink⟩ := loc.start y valid
  obtain ⟨k, hk, eq, fin⟩ := sim_trajectory loc hc hd path hlink
  have total : i + k ≤ simBudget P C D T W (M.size y) :=
    Nat.add_le_add hi (le_trans hk (Nat.add_le_add_right (Nat.mul_le_mul_right _ ht') _))
  have hgoal : iterStep M.tick (simBudget P C D T W (M.size y)) y = goal y := by
    rw [← ans]
    exact iter_padding (by rw [iter_step_add, eq]) fin total
  have hfin : M.halted (goal y) := ans ▸ fin
  refine ⟨hgoal, hfin, ?_⟩
  intro j
  rcases Nat.le_total j (simBudget P C D T W (M.size y)) with h | h
  · exact le_trans (visible_projection_bound M.tick M.size M.writes y j)
      (Nat.add_le_add_left h _)
  · rw [iter_padding hgoal hfin h, ← hgoal]
    exact visible_projection_bound M.tick M.size M.writes y _

end BinomialPredicates
