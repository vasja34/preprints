import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Joint

/-- sec:target|A population uses only the stated input addresses -/
def Lives (p : List ℕ) : Prop := ∀ x ∈ p, x < 64

/-- sec:target|One histogram as a function of the output label -/
def hist (f : ℕ → ℕ) (p : List ℕ) (a : ℕ) := (p.map f).count a

/-- sec:derive|Totals of edge weights in each bin -/
def totals (f w : ℕ → ℕ) (d : List ℕ) (a : ℕ) :=
  (d.map fun x => if f x = a then w x else 0).sum

/-- sec:derive|Changing the edge order preserves each total -/
theorem reorder {d e : List ℕ} (h : d.Perm e) (f w : ℕ → ℕ) :
    totals f w d = totals f w e := by
  funext a
  exact (h.map _).sum_eq

/-- sec:derive|A point mass contributes once per occurrence in the address list -/
theorem unit_sum (f : ℕ → ℕ) (x a : ℕ) (d : List ℕ) :
    (d.map fun z => if f z = a then (if z = x then 1 else 0 : ℕ) else 0).sum =
    if f x = a then d.count x else 0 := by
  induction d with
  | nil => simp
  | cons z d ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases k : z = x
    · subst z
      by_cases hh : f x = a <;> simp [Nat.add_comm, hh]
    · simp [k]

/-- sec:derive|Counting a list and adding input multiplicities agree -/
theorem bin_formula (f : ℕ → ℕ) (p : List ℕ) (hp : Lives p) :
    totals f (fun x => p.count x) (List.range 64) = hist f p := by
  funext a
  induction p with
  | nil => simp [totals, hist]
  | cons x p ih =>
    specialize ih (fun y h => hp y (by simp [h]))
    have hx := hp x (by simp)
    have h : ∀ z, (if f z = a then (x::p).count z else 0) =
        (if f z = a then p.count z else 0) +
        (if f z = a then (if z = x then 1 else 0) else 0) := by
      intro z
      by_cases e : f z = a <;> by_cases k : z = x <;> simp_all only [List.count_cons, beq_iff_eq] <;> grind
    unfold totals at *
    simp only [h, List.sum_map_add, unit_sum, List.count_range, hx, ↓reduceIte, ih]
    simp [hist, List.count_cons]

/-- sec:algorithm|A public check for one remaining input at a label -/
def leaf (f : ℕ → ℕ) (x : ℕ) (d : List ℕ) :=
  d.all fun y => f x != f y

/-- sec:algorithm|A list checked in deletion order on two tagged sides -/
def peels (f g : ℕ → ℕ) : List ℕ → Bool
  | [] => true
  | x::d => (leaf f x d || leaf g x d) && peels f g d

/-- sec:algorithm|Deduct one assigned weight at the chosen endpoint -/
def spend (c : ℕ → ℕ) (a t b : ℕ) := c b - (if a = b then t else 0)

/-- sec:algorithm|Candidate counts before the compulsory final check -/
def solve (f g : ℕ → ℕ) : List ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
  | [], _, _, _ => 0
  | x::d, l, r, y =>
    let t := if leaf f x d then l (f x) else r (g x)
    if y = x then t else solve f g d (spend l (f x) t) (spend r (g x) t) y

/-- thm:leaf|A leaf fixes its input multiplicity -/
theorem forced (f w : ℕ → ℕ) (x : ℕ) (d : List ℕ) (h : leaf f x d) :
    totals f w (x::d) (f x) = w x := by
  have z : ∀ y ∈ d, (if f y = f x then w y else 0) = 0 := by
    intro y hy
    have t := List.all_eq_true.mp h y hy
    simp only [bne_iff_ne] at t
    simp [Ne.symm t]
  unfold totals
  rw [List.map_cons, List.sum_cons, List.map_congr_left z]
  simp

/-- thm:leaf|Subtraction agrees with removal on realizable input -/
theorem residual (f w : ℕ → ℕ) (x : ℕ) (d : List ℕ) :
    spend (totals f w (x::d)) (f x) (w x) = totals f w d := by
  funext b
  simp [spend, totals]

/-- thm:leaf|Recovery of every weight on a certified list -/
theorem recover (f g w : ℕ → ℕ) (d : List ℕ) (h : peels f g d) :
    ∀ y ∈ d, solve f g d (totals f w d) (totals g w d) y = w y := by
  induction d with
  | nil => simp
  | cons x d ih =>
    simp only [peels, Bool.and_eq_true, Bool.or_eq_true] at h
    have t : (if leaf f x d then totals f w (x::d) (f x) else
        totals g w (x::d) (g x)) = w x := by
      split
      · exact forced f w x d (by assumption)
      · exact forced g w x d (h.1.resolve_left (by assumption))
    intro y hy
    rw [solve]
    simp only [t, residual]
    split
    · subst y
      rfl
    · exact ih h.2 y ((List.mem_cons.mp hy).resolve_left (by assumption))

/-- thm:leaf|A certificate covers all addresses and passes the leaf check -/
def Cert (f g : ℕ → ℕ) (d : List ℕ) :=
  decide (d.Perm (List.range 64)) && peels f g d

/-- thm:leaf|The two released histograms determine the population with multiplicity -/
theorem separate {f g : ℕ → ℕ} {d p q : List ℕ} (h : Cert f g d)
    (hp : Lives p) (hq : Lives q) (hf : hist f p = hist f q) (hg : hist g p = hist g q) :
    p.Perm q := by
  unfold Cert at h
  have e := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
  have step : ∀ s, Lives s → ∀ y ∈ d, solve f g d (hist f s) (hist g s) y = s.count y := by
    intro s hs y hy
    rw [← bin_formula f s hs, ← bin_formula g s hs, ← reorder e, ← reorder e g]
    exact recover f g _ d (Bool.and_eq_true _ _ |>.mp h).2 y hy
  rw [List.perm_iff_count]
  intro y
  by_cases b : y < 64
  · have hy : y ∈ d := e.mem_iff.mpr (List.mem_range.mpr b)
    rw [← step p hp y hy, ← step q hq y hy, hf, hg]
  · rw [List.count_eq_zero_of_not_mem (fun a => b (hp y a)),
        List.count_eq_zero_of_not_mem (fun a => b (hq y a))]


/-- sec:object|Add the counts of disjoint sample parts -/
theorem pool (f : ℕ → ℕ) (p q : List ℕ) (a : ℕ) :
    hist f (p ++ q) a = hist f p a + hist f q a := by
  simp [hist, List.count_append]

/-- sec:object|A change of listing preserves every histogram -/
theorem exchange {p q : List ℕ} (h : p.Perm q) (f : ℕ → ℕ) :
    hist f p = hist f q := funext (h.map f).count_eq

/-- thm:leaf|Exact re-encoding accepts precisely realizable endpoint pairs -/
theorem validate (f g : ℕ → ℕ) (d : List ℕ) (h : peels f g d) (l r : ℕ → ℕ) :
    (totals f (solve f g d l r) d = l ∧ totals g (solve f g d l r) d = r) ↔
    ∃ w, totals f w d = l ∧ totals g w d = r := by
  constructor
  · exact fun a => ⟨_,a⟩
  · rintro ⟨w,rfl,rfl⟩
    have e : ∀ j, totals j (solve f g d (totals f w d) (totals g w d)) d = totals j w d := by
      intro j
      funext a
      unfold totals
      congr 1
      exact List.map_congr_left fun x hx => congrArg (fun n => if j x = a then n else 0) (recover f g w d h x hx)
    exact ⟨e f,e g⟩

end Joint
