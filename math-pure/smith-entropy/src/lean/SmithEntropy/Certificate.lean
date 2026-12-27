module

public import SmithEntropy.Corners
public import SmithEntropy.Classification

@[expose] public section
noncomputable section

/-! A completed transcript uniquely determines a profile exactly when it covers both kinds of corners. -/

namespace SmithEntropy.Layers

open Function Finset
variable {B r : ℕ} {x y : Profile}
variable {p : Prime} {k : ℕ} {q : Query} {S : Finset Query}

def Certifies (B r : ℕ) (x : Profile) (S : Finset Query) : Prop :=
  ∀ y, Valid B r y → (∀ q ∈ S, x q = y q) → x = y

def certificate (B r : ℕ) (x : Profile) : Finset Query := by
  classical
  exact (grid B).filter (Corner B r x)

theorem Valid.corner_in (h : Valid B r x) (a : Corner B r x q) : q ∈ grid B := by
  rcases q with ⟨p,k⟩
  rcases a with z|⟨s,b⟩
  · exact h.visible (lt_of_le_of_lt (Nat.zero_le _) z)
  · exact (h.raise s b).visible (q:=(p,k)) (by simp [raiseCell])

theorem Valid.obligatory (h : Valid B r x) (d : Certifies B r x S) (a : Corner B r x q) :
    q ∈ S := by
  by_contra absent
  have ne : ∀ i ∈ S, i ≠ q := fun i hi e => absent (e ▸ hi)
  rcases q with ⟨p,k⟩
  rcases a with z|⟨s,b⟩
  · have e := congrFun (d _ (h.lower z) (fun i hi => (update_of_ne (ne i hi) _ _).symm)) (p,k)
    simp only [lowerCell,update_self] at e
    change x (p,k+1) < x (p,k) at z
    omega
  · have e := congrFun (d _ (h.raise s b) (fun i hi => (update_of_ne (ne i hi) _ _).symm)) (p,k)
    simp [raiseCell] at e

theorem Valid.forced_floor (h : Valid B r x) (g : Valid B r y)
    (keep : ∀ i, Corner B r x i → x i = y i) : x ≤ y := by
  rintro ⟨p,k⟩
  have aux (n : ℕ) : ∀ j, B ≤ j+n → x (p,j) ≤ y (p,j) := by
    induction n with
    | zero =>
      intro j hj
      have e : (p,j) ∉ grid B := by
        rw [mem_grid]
        exact not_le.mpr (lt_trans (by omega : B < j+1) (Nat.lt_pow_self p.property.one_lt))
      rw [h.outside e]
      exact Nat.zero_le _
    | succ n ih =>
      intro j hj
      by_cases e : x (p,j+1) < x (p,j)
      · exact (keep (p,j) (Or.inl e)).le
      · exact (le_of_not_gt e).trans ((ih (j+1) (by omega)).trans (g.down p (Nat.le_succ _)))
  exact aux B k (by omega)

theorem affordable_growth (g : Valid B r y) (le : x ≤ y) (lt : x q < y q) :
    order B x * q.1.val ≤ B := by
  have he : raiseCell x q ≤ y := by
    intro i
    by_cases e : i = q
    · subst i;rw [raiseCell, update_self];exact lt
    · rw [raiseCell,update_of_ne e];exact le i
  have h := cost_inc he (insert q (grid B))
  rw [price_of_cell x (mem_insert_self _ _)] at h
  exact (Nat.mul_le_mul_right _ (cost_mono x (subset_insert q _))).trans
    (h.trans (g.budget _))

theorem Valid.certificate_iff (h : Valid B r x) :
    Certifies B r x S ↔ certificate B r x ⊆ S := by
  classical
  refine ⟨fun c i hi => h.obligatory c (mem_filter.mp hi).2,?_⟩
  intro sub y g same
  have keep (i) (a : Corner B r x i) := same i (sub (mem_filter.mpr ⟨h.corner_in a,a⟩))
  have le := h.forced_floor g keep
  funext q
  rcases q with ⟨p,k⟩
  induction k with
  | zero =>
    rcases (le (p,0)).eq_or_lt with e|e
    · exact e
    exact keep (p,0) (Or.inr ⟨e.trans_le (g.width _),affordable_growth g le e⟩)
  | succ k ih =>
    rcases (le (p,k+1)).eq_or_lt with e|e
    · exact e
    have s := e.trans_le (g.down p (Nat.le_succ k))
    rw [← ih] at s
    exact keep (p,k+1) (Or.inr ⟨s,affordable_growth g le e⟩)

theorem least_certificate (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (h : Realizable I J x) :
    IsLeast {s : Finset Query | ∀ y, Realizable I J y → (∀ i ∈ s, x i = y i) → x = y}
      (certificate (limit I J) (width I J) x) := by
  simp_rw [attainable] at h ⊢
  exact ⟨h.certificate_iff.mpr le_rfl, fun _ hs => h.certificate_iff.mp hs⟩

end SmithEntropy.Layers
