module

public import UnaryHeights.Finite.Search
public import UnaryHeights.Finite.Budget

@[expose] public section

/-! A transcript depends on the source. The lists do not. -/

noncomputable section
namespace HeightTest.Search
open ArithmeticProofFramework

variable (A B : ArithmeticGaussianGeometry) (p : Nat.Primes)

def ask (u : Unary) (q : ℚ) : Bool := by
  classical
  exact decide (0 < (Word.move q u).height A p)

theorem honest (u : Unary) (q : ℚ) :
    ask A p u q = true ↔ (q : ℝ) < u.height A p := by
  simp [ask, Word.offset]

def request (b : ℕ) (l h : ℚ) (u : Unary) : List (Unary × ℚ) :=
  let q := (bisect (ask A p u) b l h).lo
  if q = l then [] else [(u,q)]

def replies (b : ℕ) (l h : ℚ) (L : List Unary) :=
  L.flatMap (request A p b l h)

def inquiries (b : ℕ) (l h : ℚ) (L : List Unary) :=
  L.flatMap (fun u => (bisect (ask A p u) b l h).log.map (fun v => (u,v)))

theorem budget (b : ℕ) (l h : ℚ) (L : List Unary) :
    (inquiries A p b l h L).length = L.length * b ∧
    (replies A p b l h L).length ≤ L.length := by
  induction L with
  | nil => simp [inquiries, replies]
  | cons u L ih =>
    unfold inquiries replies at *
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      length, Nat.succ_mul, ih.1]
    have w : (request A p b l h u).length ≤ 1 := by
      dsimp only [request]
      split <;> simp
    omega

theorem no_rounds (l h : ℚ) (L : List Unary) : replies A p 0 l h L = [] := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [replies, List.flatMap_cons, ← replies, ih]
    simp [request, bisect]

theorem previously_yes (b : ℕ) (l h : ℚ) (L : List Unary) (v : Unary × ℚ)
    (m : v ∈ replies A p b l h L) :
    (v.1,v.2,true) ∈ inquiries A p b l h L ∧
    0 < (Word.move v.2 v.1).height A p := by
  obtain ⟨u,w,r⟩ := List.mem_flatMap.mp m
  dsimp only [request] at r
  split at r
  · contradiction
  next z =>
    obtain rfl := List.mem_singleton.mp r
    have d := (lower (ask A p u) b l h).resolve_left z
    have e := faithful (ask A p u) b l h _ d
    refine ⟨List.mem_flatMap.mpr ⟨u,w,List.mem_map.mpr ⟨_,d,rfl⟩⟩, ?_⟩
    exact of_decide_eq_true e

/-- The source needs both endpoints. Only the lower endpoint is needed for the target. -/
def Bounded (l h : ℚ) (L : List Unary) :=
  ∀ u ∈ L, (l : ℝ) ≤ u.height A p ∧ u.height A p ≤ (h : ℝ) ∧ (l : ℝ) ≤ u.height B p

def Preserved (b : ℕ) (l h : ℚ) (L : List Unary) :=
  ∀ v ∈ replies A p b l h L, 0 < (Word.move v.2 v.1).height B p

variable {A B p} {l h : ℚ} {L F G : List Unary} {b : ℕ}

theorem individual (c : Bounded A B p l h L) (g : Preserved A B p b l h L)
    (u : Unary) (m : u ∈ L) :
    u.height A p - u.height B p ≤ ((h : ℝ) - l) / 2^b := by
  apply estimate (honest A p u) b l h (c u m).1 (c u m).2.1 (c u m).2.2
  intro z
  have e := g (u, (bisect (ask A p u) b l h).lo)
    (List.mem_flatMap.mpr ⟨u,m,by simp [request, z]⟩)
  simpa [Word.offset] using e

theorem sum_bound (c : Bounded A B p l h L) (g : Preserved A B p b l h L)
    (S : List Unary) (t : S ⊆ L) :
    heightSum A p S - heightSum B p S ≤ (S.length : ℝ) * (((h : ℝ) - l) / 2^b) := by
  induction S with
  | nil => simp
  | cons u S ih =>
    have v := individual c g u (t List.mem_cons_self)
    have w := ih (fun _ m => t (List.mem_cons_of_mem _ m))
    rw [total_cons, total_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    linarith

variable {i : Type} [Fintype i]

theorem adaptive {x : Word i} (f : ∀ C, heightSum C p F = x.height C p)
    (s : heightSum A p (F ++ G) = heightSum B p (F ++ G))
    (c : Bounded A B p l h (F ++ G)) (g : Preserved A B p b l h (F ++ G)) :
    -(G.length : ℝ) * (((h : ℝ) - l) / 2^b) ≤ x.height A p - x.height B p ∧
    x.height A p - x.height B p ≤ (F.length : ℝ) * (((h : ℝ) - l) / 2^b) := by
  have a := sum_bound c g F (List.subset_append_left F G)
  have d := sum_bound c g G (List.subset_append_right F G)
  rw [total_append, total_append, f A, f B] at s
  rw [f A, f B] at a
  rw [neg_mul]
  exact ⟨by linarith,a⟩

theorem standard_bounds (p : Nat.Primes) (L : List Unary) :
    Bounded A B p (-(radius L : ℚ)) (radius L : ℚ) L := by
  intro u m
  rw [Rat.cast_neg, Rat.cast_natCast]
  exact ⟨(abs_le.mp (holds m A p)).1, (abs_le.mp (holds m A p)).2, (abs_le.mp (holds m B p)).1⟩

theorem refused (v : Unary × ℚ) (m : v ∈ replies A p b l h L)
    (h : ¬ 0 < (Word.move v.2 v.1).height B p) :
    0 < (Word.move v.2 v.1).height A p ∧ (Word.move v.2 v.1).height B p ≤ 0 :=
  ⟨(previously_yes _ _ _ _ _ _ _ m).2, not_lt.mp h⟩

end HeightTest.Search
