module

public import UnaryHeights.Finite.Balance
public import UnaryHeights.Finite.Grid
public import UnaryHeights.Observations.Rank

@[expose] public section

/-! A finite, prior list of bit positions estimates the signed change of a
single height. The two coefficients count two different lists. -/

noncomputable section
namespace HeightTest
open ArithmeticProofFramework

def radius : List Unary → ℕ
  | [] => 0
  | u :: L => max ⌈u.width⌉₊ (radius L)

theorem holds {L : List Unary} {u : Unary} (h : u ∈ L)
    (A : ArithmeticGaussianGeometry) (p : Nat.Primes) : |u.height A p| ≤ radius L := by
  have a : u.width ≤ (radius L : ℚ) := by
    induction L with
    | nil => contradiction
    | cons v L ih =>
      rcases List.mem_cons.mp h with h|h
      · subst v
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
      · exact (ih h).trans (Nat.cast_le.mpr (le_max_right _ _))
  exact (u.bound A p).trans (by exact_mod_cast a)

/-- A scheduled position asks only for positivity of a word, with no real oracle. -/
def question (k : ℕ) (u : Unary) (j : ℤ) : Unary := .move ((j : ℚ) / k) u

theorem yes (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (u : Unary) (k : ℕ) (j : ℤ) :
    0 < (question k u j).height A p ↔ (j : ℝ) / k < u.height A p := by
  simp only [question, Word.offset, Fintype.card_unit, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast, Nat.cast_one, mul_one, sub_pos]

def GridTransfer (A B : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (L : List Unary) (N k : ℕ) : Prop :=
  ∀ s ∈ Grid.schedule L N k, 0 < (question k s.1 s.2).height A p →
    0 < (question k s.1 s.2).height B p

variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {k N : ℕ}
  {i : Type} [Fintype i]

theorem transfer_one {L : List Unary} {u : Unary} (hk : 0 < k)
    (g : GridTransfer A B p L N k) (m : u ∈ L) (b : |u.height B p| ≤ N) :
    u.height A p - u.height B p ≤ 1 / (k : ℝ) := by
  apply Grid.bound hk b
  intro j hj h
  exact (yes B p u k j).mp (g (u, j) (Grid.covers.mpr ⟨m, hj⟩) ((yes A p u k j).mpr h))

theorem transfer_sum {L : List Unary} (hk : 0 < k)
    (g : GridTransfer A B p L (radius L) k) (S : List Unary) (m : S ⊆ L) :
    heightSum A p S - heightSum B p S ≤ (S.length : ℝ) / k := by
  induction S with
  | nil => simp
  | cons u S ih =>
    have v : u ∈ L := m List.mem_cons_self
    have r := transfer_one hk g v (holds v B p)
    have t := ih (fun _ u => m (List.mem_cons_of_mem _ u))
    rw [total_cons, total_cons, List.length_cons, Nat.cast_succ, add_div]
    linarith

theorem two_sides {x : Word i} {F G : List Unary}
    (f : ∀ C : ArithmeticGaussianGeometry, heightSum C p F = x.height C p)
    (c : heightSum A p (F ++ G) = heightSum B p (F ++ G)) (hk : 0 < k)
    (g : GridTransfer A B p (F ++ G) (radius (F ++ G)) k) :
    -(G.length : ℝ) / k ≤ x.height A p - x.height B p ∧
    x.height A p - x.height B p ≤ (F.length : ℝ) / k := by
  have l := transfer_sum hk g G (List.subset_append_right F G)
  have r := transfer_sum hk g F (List.subset_append_left F G)
  rw [total_append, total_append, f A, f B] at c
  rw [f A, f B] at r
  rw [neg_div]
  exact ⟨by linarith, r⟩

/-- All choices are made outside the quantifiers over systems, primes and precision.
The first list uses precisely the supplied order. -/
theorem finite_comparison (d : ℕ) [DecidableEq i] (order : i ≃ Fin d) (x : Word i) :
    ∃ (F G : List Unary) (N : ℕ),
      F = peel d order x ∧ G = partners x ∧ N = radius (F ++ G) ∧ F.length = d ∧
      (∀ C p, heightSum C p F = x.height C p) ∧
      (∀ A B p, heightSum A p (F ++ G) = heightSum B p (F ++ G)) ∧
      (∀ u ∈ F ++ G, ∀ C p, |u.height C p| ≤ (N : ℝ)) ∧
      (∀ k, (Grid.schedule (F ++ G) N k).length =
        (d + G.length) * (2 * N * k + 1)) ∧
      ∀ A B p (k : ℕ), 0 < k → GridTransfer A B p (F ++ G) N k →
        -(G.length : ℝ) / k ≤ x.height A p - x.height B p ∧
        x.height A p - x.height B p ≤ (d : ℝ) / k := by
  let F := peel d order x
  let G := partners x
  have hf (C : ArithmeticGaussianGeometry) (p : Nat.Primes) :
      heightSum C p F = x.height C p := peel_total C p d order x
  have count : F.length = d := peel_count d order x
  have fixed (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) :
      heightSum A p (F ++ G) = heightSum B p (F ++ G) := by
    rw [total_append, total_append, hf, hf]
    exact constant_total A B p x
  refine ⟨F, G, radius (F ++ G), rfl, rfl, rfl, count, hf, fixed,
    fun _ h => holds h, ?_, ?_⟩
  · intro k
    rw [Grid.cost, count]
  · intro A B p k hk g
    have v := two_sides (fun C => hf C p) (fixed A B p) hk g
    rwa [count] at v

def batch (x : Word i) : List Unary := flag x ++ partners x

theorem finite_default (x : Word i) (hk : 0 < k)
    (h : GridTransfer A B p (batch x) (radius (batch x)) k) :
    -((partners x).length : ℝ) / k ≤ x.height A p - x.height B p ∧
    x.height A p - x.height B p ≤ (Fintype.card i : ℝ) / k := by
  have c : heightSum A p (flag x ++ partners x) = heightSum B p (flag x ++ partners x) := by
    rw [total_append, total_append, flag_total, flag_total]
    exact constant_total A B p x
  have z := two_sides (fun C => flag_total C p x) c hk h
  rwa [flag_count] at z

/-- This exact consequence concerns a fixed word and all meshes. -/
theorem all_meshes (x : Word i)
    (g : ∀ k : ℕ, 0 < k → GridTransfer A B p (batch x) (radius (batch x)) k) :
    x.height A p = x.height B p := by
  have a := Grid.vanish (Fintype.card i) (fun k hk => (finite_default x hk (g k hk)).2)
  have b : x.height B p - x.height A p ≤ 0 := by
    apply Grid.vanish (partners x).length
    intro k hk
    have z := (finite_default x hk (g k hk)).1
    rw [neg_div] at z
    linarith
  exact le_antisymm (sub_nonpos.mp a) (sub_nonpos.mp b)

theorem from_positive
    (h : ∀ u : Unary, 0 < u.height A p → 0 < u.height B p) : Equal A B p :=
  fun x => all_meshes x (fun _ _ _ _ => h _)

end HeightTest
