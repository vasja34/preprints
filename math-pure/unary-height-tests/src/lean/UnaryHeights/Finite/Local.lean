module

public import UnaryHeights.Finite.Interval

@[expose] public section

/-! The single-level result uses only named tests from that same quotient. -/

noncomputable section
namespace HeightTest.Level
open ArithmeticProofFramework RankComparison

variable {i : Type} [Fintype i] {n : ℕ} {x : Word i}

def supplement (n : ℕ) : {j : Type} → [Fintype j] → Word j → List Unary
  | _, _, @Word.base _ _ => []
  | _, _, @Word.seed _ _ _ _ => []
  | _, _, @Word.move _ _ _ _ => []
  | _, _, @Word.add _ _ f g t x y =>
    letI := f
    letI := g
    narrow n (.cut t x y) ++ supplement n x ++ supplement n y
  | _, _, @Word.cut _ _ f g t x y =>
    letI := f
    letI := g
    narrow n (.add t x y) ++ supplement n x ++ supplement n y

theorem supplement_spec (h : Common n x) :
    (∀ u ∈ supplement n x, Common n u) ∧
    ∀ A B p, x.height A p + heightSum A p (supplement n x) =
      x.height B p + heightSum B p (supplement n x) := by
  induction h with
  | top | bot => simp [supplement, Word.ground, Word.offset]
  | name a =>
    refine ⟨by simp [supplement], ?_⟩
    intro A B p
    have eq : num A (.gen a) = num B (.gen a) :=
      (A.toGaussianGeometry.step_eq_norm a.1.property a.2).trans
        (B.toGaussianGeometry.step_eq_norm a.1.property a.2).symm
    simp [supplement, Word.closed_form, eq]
  | @add i j _ _ t x y h g v w =>
    obtain ⟨_,e,r⟩ := narrow_spec (h.cut t g)
    refine ⟨?_, ?_⟩
    · intro u m
      simp only [supplement, List.mem_append] at m
      exact m.elim (fun a => a.elim (e u) (v.1 u)) (w.1 u)
    · intro A B p
      simp only [supplement, total_append, r]
      linarith only [v.2 A B p, w.2 A B p, Word.conservation A p t x y, Word.conservation B p t x y]
  | @cut i j _ _ t x y h g v w =>
    obtain ⟨_,e,r⟩ := narrow_spec (h.add t g)
    refine ⟨?_, ?_⟩
    · intro u m
      simp only [supplement, List.mem_append] at m
      exact m.elim (fun a => a.elim (e u) (v.1 u)) (w.1 u)
    · intro A B p
      simp only [supplement, total_append, r]
      linarith only [v.2 A B p, w.2 A B p, Word.conservation A p t x y, Word.conservation B p t x y]

def listAt (n : ℕ) (x : Word i) := narrow n x ++ supplement n x

theorem list_spec (h : Common n x) :
    (∀ u ∈ listAt n x, Common n u) ∧
    radius (listAt n x) ≤ n ∧
    ∀ A B p, heightSum A p (listAt n x) = heightSum B p (listAt n x) := by
  obtain ⟨_,e,r⟩ := narrow_spec h
  obtain ⟨d,g⟩ := supplement_spec h
  have f : ∀ u ∈ listAt n x, Common n u := fun u m => (List.mem_append.mp m).elim (e u) (d u)
  refine ⟨f, ?_, ?_⟩
  · simpa only [Nat.ceil_natCast] using radius_bound (fun u m => width_le (f u m))
  · intro A B p
    rw [listAt, total_append, total_append, r, r]
    exact g A B p

variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes}
theorem finite_level (h : Common n x) {k : ℕ} (hk : 0 < k)
    (g : GridTransfer A B p (listAt n x) (radius (listAt n x)) k) :
    -((supplement n x).length : ℝ) / k ≤ x.height A p - x.height B p ∧
    x.height A p - x.height B p ≤ (Fintype.card i : ℝ) / k := by
  obtain ⟨a,_,f⟩ := narrow_spec h
  have s := two_sides (x := x) (F := narrow n x) (G := supplement n x)
    (fun C => f C p) ((list_spec h).2.2 A B p) hk g
  rwa [a] at s

/-- One free variable, arbitrary labelled witnesses, rational thresholds. -/
def Forward (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (n : ℕ) :=
  ∀ (e : Formula Unit) (q : ℚ), (q : ℝ) < weight A p n e → (q : ℝ) < weight B p n e

theorem local_rise (g : Forward A B p n) {u : Unary} (h : Common n u) :
    u.height A p ≤ u.height B p := by
  obtain ⟨e,t⟩ := to_formula h
  by_contra! gap
  have l : weight B p n e < weight A p n e := by
    rw [weight_height A p n t, weight_height B p n t]
    exact add_lt_add_left gap _
  obtain ⟨q,a,b⟩ := exists_rat_btwn l
  exact (g e q b).not_ge a.le

theorem local_all (g : Forward A B p n) (L : List Unary) (h : ∀ u ∈ L, Common n u) :
    heightSum A p L ≤ heightSum B p L := by
  induction L with
  | nil => simp
  | cons u L ih =>
    rw [total_cons, total_cons]
    exact add_le_add (local_rise g (h u List.mem_cons_self))
      (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

theorem unary_table : Forward A B p n ↔ SameTable A B p n := by
  constructor
  · intro g
    apply (translation A B p n).mpr
    intro i _ x h
    obtain ⟨_,l,r⟩ := narrow_spec h
    obtain ⟨e,f⟩ := supplement_spec h
    have a := local_all g _ l
    rw [r,r] at a
    linarith only [a, local_all g _ e, f A B p]
  · intro t e q u
    rwa [← t e]

end HeightTest.Level
