module

public import UnaryHeights.Finite.Shallow
public import UnaryHeights.Finite.Translation

@[expose] public section

/-! At a fixed prime, the same unary lists can be read in the residue layer. -/

noncomputable section
namespace HeightTest.FirstDepth
open ArithmeticProofFramework RankComparison

variable {i : Type} [Fintype i] {x : Word i} {A B : ArithmeticGaussianGeometry}
  {p : Nat.Primes} {k w : ℕ}

/-- The choice of coordinate orders and hence of probes precedes both geometries. -/
def expand (p : Nat.Primes) (w : ℕ) (u : Unary) : List Probe := by
  classical
  exact if h : Whole u ∧ u.width ≤ w then (h.1.layers p w h.2).choose else []

theorem occurrence (p : Nat.Primes) {u : Unary} (h : Whole u ∧ u.width ≤ w) :
    (expand p w u).length = 2*w ∧ ∀ C : ArithmeticGaussianGeometry,
      total C p (expand p w u) = u.height C p + w := by
  classical
  rw [expand, dite_eq_left h]
  simpa only [Fintype.card_unit, mul_one, Nat.cast_one, total] using
    (h.1.layers p w h.2).choose_spec

theorem block (p : Nat.Primes) (F : List Unary) (h : ∀ u ∈ F, Whole u ∧ u.width ≤ w) :
    (F.flatMap (expand p w)).length = 2*w*F.length ∧ ∀ C : ArithmeticGaussianGeometry,
      total C p (F.flatMap (expand p w)) = heightSum C p F + w * (F.length : ℝ) := by
  induction F with
  | nil => simp [total]
  | cons u F ih =>
    obtain ⟨d, f⟩ := occurrence p (h u List.mem_cons_self)
    obtain ⟨m, g⟩ := ih (fun _ a => h _ (List.mem_cons_of_mem _ a))
    rw [List.flatMap_cons, List.length_append, List.length_cons, d, m]
    refine ⟨by ring, fun C => ?_⟩
    unfold total at *
    rw [List.map_append, List.sum_append, f, g, total_cons, Nat.cast_succ]
    ring

def probes (p : Nat.Primes) (w : ℕ) (x : Word i) : List Probe :=
  (batch x).flatMap (expand p w)

theorem valid (h : Whole x) (b : x.width ≤ w) :
    ∀ u ∈ batch x, Whole u ∧ u.width ≤ w := by
  intro u m
  rcases List.mem_append.mp m with a|a
  · exact ⟨h.flag_all u a, (flag_width x u a).le.trans b⟩
  · exact ⟨h.partners_all u a, (partners_width x u a).trans b⟩

theorem positions (h : Whole x) (b : x.width ≤ w) (p : Nat.Primes) (k : ℕ) :
    (schedule (probes p w x) k).length =
      (Fintype.card i + (partners x).length) * (2*w) * (k+1) := by
  rw [cost, probes, (block p _ (valid h b)).1, batch, List.length_append, flag_count, mul_comm (2*w)]

set_option maxHeartbeats 750000 in
theorem comparison (h : Whole x) (b : x.width ≤ w) (hk : 0 < k)
    (s : Sends A B p (probes p w x) k) :
    -((2*w*(partners x).length : ℕ) : ℝ) / k ≤ x.height A p - x.height B p ∧
      x.height A p - x.height B p ≤ ((2*w*Fintype.card i : ℕ) : ℝ) / k := by
  obtain ⟨d, f⟩ := block p (HeightTest.flag x)
    (fun u m => valid h b u (List.mem_append_left _ m))
  obtain ⟨m, g⟩ := block p (partners x)
    (fun u a => valid h b u (List.mem_append_right _ a))
  rw [probes, batch, List.flatMap_append] at s
  have r := summed hk s _ (List.subset_append_left _ _)
  have l := summed hk s _ (List.subset_append_right _ _)
  rw [f, f, d, flag_count, flag_total, flag_total, add_sub_add_right_eq_sub] at r
  rw [g, g, m, add_sub_add_right_eq_sub] at l
  rw [neg_div]
  exact ⟨by linarith only [l, constant_total A B p x], r⟩

theorem all_meshes (h : Whole x) (b : x.width ≤ w)
    (s : ∀ k, 0 < k → Sends A B p (probes p w x) k) : x.height A p = x.height B p := by
  have r := Grid.vanish (2*w*Fintype.card i) (fun k t => (comparison h b t (s k t)).2)
  have l : x.height B p - x.height A p ≤ 0 := by
    refine Grid.vanish (2*w*(partners x).length) (fun k t => ?_)
    have g := (comparison h b t (s k t)).1
    rw [neg_div] at g
    linarith only [g]
  exact le_antisymm (sub_nonpos.mp r) (sub_nonpos.mp l)

/-- All rational thresholds of one-layer projections, expressed in the word language. -/
def Positive (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  ∀ q r, 0 < (question q r).height A p → 0 < (question q r).height B p

def Agree (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  ∀ {j : Type} [Fintype j] (y : Word j), Whole y → y.height A p = y.height B p

theorem exactly : Positive A B p ↔ Agree A B p := by
  constructor
  · intro g j _ y h
    exact all_meshes h (Nat.le_ceil y.width) (fun _ _ s _ => g s.1 _)
  · intro h q r
    rw [yes, yes, measured, measured, h (projection q) (whole q)]
    exact id

theorem read_order : Positive A B p ↔ Ranking A B p := by
  rw [ranking_iff, transfer_iff]
  constructor
  · intro g q
    rw [measured, measured, exactly.mp g (projection q) (whole q)]
  · intro g q r
    rw [yes, yes]
    exact fun a => a.trans_le (g q)

theorem from_level {n : ℕ} (h : Level.Common n x) : Whole x := by
  induction h with
  | top => exact .base _
  | bot j => simpa only [Int.cast_natCast] using Whole.move (n : ℤ) (.base j)
  | name => exact .seed _ _
  | add t _ _ a b => exact .add t a b
  | cut t _ _ a b => exact .cut t a b

theorem tables (g : Positive A B p) (n : ℕ) : Level.SameTable A B p n :=
  (Level.translation A B p n).mpr fun y h => exactly.mp g y (from_level h)

end HeightTest.FirstDepth
