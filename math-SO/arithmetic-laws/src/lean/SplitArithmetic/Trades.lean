import SplitArithmetic.Buffers
import Mathlib.Tactic.Abel

/-! Formal interface to the reversible bag comparison. The empty context
is convenient. It will never serve as an object in the group of classes. -/
namespace SplitArithmetic
open Matrix
variable {ι : Type} [DecidableEq ι]

inductive Trade (P : ArrayZ ι) : Col ι → Col ι → Prop
  | same {x} (hx : 0 ≤ x) : Trade P x x
  | split (j) : Trade P (piece j) (P.col j)
  | reverse {x y} : Trade P x y → Trade P y x
  | next {x y z} : Trade P x y → Trade P y z → Trade P x z
  | join {x y u v} : Trade P x y → Trade P u v → Trade P (x + u) (y + v)

variable {P : ArrayZ ι} {x y z : Col ι}

theorem peel (h : 0 ≤ x) {i : ι} (e : 0 < x i) :
    ∃ r, 0 ≤ r ∧ x = piece i + r := by
  refine ⟨x - piece i, ?_, by abel⟩
  intro j
  change 0 ≤ x j - piece i j
  rw [piece_at]
  split
  · subst j
    omega
  · simpa using h j

structure Growing (P : ArrayZ ι) : Prop where
  natural : ∀ j, 0 ≤ P.col j
  reach : Joined P
  pieces : ∀ i, ∃ v w r, 0 ≤ r ∧ P.col i = piece v + piece w + r

theorem Sheet.grows (s : Sheet P) : Growing P := by
  refine ⟨fun j => (split_legal s.two j).1,s.reach,fun i => ?_⟩
  obtain ⟨v,w,h⟩ := s.two i
  exact ⟨v,w,0,le_rfl,by rw [h,add_zero]⟩

theorem path (s : Growing P) (i j : ι) :
    ∃ r, 0 ≤ r ∧ Trade P (piece i) (piece j + r) := by
  refine s.reach (fun k => ∃ r, 0 ≤ r ∧ Trade P (piece i) (piece k + r)) ?_ ?_ j
  · exact ⟨i, 0, le_rfl, by rw [add_zero]; exact .same (piece_bag i).1⟩
  intro a c hc h
  obtain ⟨r, hr, t⟩ := hc
  obtain ⟨z, hz, eq⟩ := peel (s.natural c) (i := a) h
  refine ⟨z + r, add_nonneg hz hr, t.next ?_⟩
  rw [← add_assoc, ← eq]
  exact .join (.split c) (.same hr)

theorem two_paths (s : Growing P) (i : ι) (y z : Col ι)
    (a : ∀ k, ∃ r, 0 ≤ r ∧ Trade P (piece k) (y + r))
    (b : ∀ k, ∃ r, 0 ≤ r ∧ Trade P (piece k) (z + r)) :
    ∃ r, 0 ≤ r ∧ Trade P (piece i) ((y + z) + r) := by
  obtain ⟨v, w, d, hd, hv⟩ := s.pieces i
  obtain ⟨r, hr, tr⟩ := a v
  obtain ⟨t, ht, tt⟩ := b w
  refine ⟨r + t + d, add_nonneg (add_nonneg hr ht) hd, (Trade.split i).next ?_⟩
  rw [hv, ← add_assoc (y+z), add_add_add_comm y z r t]
  exact (tr.join tt).join (.same hd)

variable [Fintype ι]

theorem piles {p : Col ι → Prop} (u : 0 ≤ x) (z : p 0)
    (one : ∀ j, p (piece j)) (sum : ∀ a b, p a → p b → p (a+b)) : p x := by
  have rep (i : ι) (n : ℕ) : p (n • piece i) := by
    induction n with
    | zero => rwa [zero_smul]
    | succ n ih => rw [succ_nsmul]; exact sum _ _ ih (one i)
  have ident : ∑ i, (x i).toNat • piece i = x := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (Finset.univ_sum_single x)
    intro i _
    rw [piece, ← Pi.single_smul', nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (u i)]
  exact ident ▸ Finset.sum_induction (fun i => (x i).toNat • piece i) p sum z
    (fun i _ => rep _ _)

theorem cover (s : Growing P) (h : 0 ≤ y) (i : ι) :
    ∃ r, 0 ≤ r ∧ Trade P (piece i) (y + r) := by
  revert i
  apply piles (p := fun y => ∀ i, ∃ r, 0 ≤ r ∧ Trade P (piece i) (y + r)) h
  · intro i
    exact ⟨piece i, (piece_bag i).1, by rw [zero_add]; exact .same (piece_bag i).1⟩
  · exact fun j i => path s i j
  · exact fun y z a b i => two_paths s i y z a b

theorem absorb (s : Growing P) (h : 0 ≤ z) (i : ι) :
    ∃ w, 0 ≤ w ∧ ∀ u, Bag u → Trade P u (u + (z+w)) := by
  obtain ⟨w, h₁, h₂⟩ := cover s (add_nonneg (show 0 ≤ piece i from (piece_bag i).1) h) i
  rw [add_assoc] at h₂
  refine ⟨w, h₁, ?_⟩
  intro u hu
  obtain ⟨j, hj⟩ := locate hu
  obtain ⟨a, ha, rfl⟩ := peel (show 0 ≤ u from hu.1) hj
  obtain ⟨b, hb, eq⟩ := path s j i
  have f := eq.join (Trade.same ha)
  rw [add_assoc] at f
  refine f.next (Trade.next ?_ ((f.reverse).join (.same (add_nonneg h h₁))))
  rw [add_right_comm (piece i) (b + a)]
  exact h₂.join (.same (add_nonneg hb ha))

theorem cancel_trades (s : Growing P) (u : Bag x) (v : Bag y) (h : 0 ≤ z)
    (g : Trade P (x+z) (y+z)) : Trade P x y := by
  obtain ⟨i, _⟩ := locate u
  obtain ⟨w, hw, r⟩ := absorb s h i
  have t := g.join (.same hw)
  rw [add_assoc, add_assoc] at t
  exact (r x u).next (t.next (r y v).reverse)

theorem simultaneous (n : 0 ≤ x) (P : ArrayZ ι) : Trade P x (P *ᵥ x) := by
  apply piles (p := fun y => Trade P y (P *ᵥ y)) n
  · rw [mulVec_zero]
    exact .same le_rfl
  · intro i
    rw [piece, mulVec_single_one]
    exact .split i
  · intro a b ha hb
    rw [mulVec_add]
    exact ha.join hb

def boundary (P : ArrayZ ι) (x : Col ι) := x - P *ᵥ x

theorem boundaries (t : Trade P x y) : ∃ z, x - y = boundary P z := by
  induction t with
  | same => exact ⟨0, by simp [boundary]⟩
  | split j => exact ⟨piece j, by simp [boundary, piece]⟩
  | reverse _ ih =>
    obtain ⟨z, e⟩ := ih
    refine ⟨-z, ?_⟩
    rw [← neg_sub, e, boundary, boundary, mulVec_neg]
    abel
  | @next x y z _ _ h g =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := g
    refine ⟨a+b, ?_⟩
    rw [← sub_add_sub_cancel x y z, ha, hb]
    simp only [boundary, mulVec_add]
    abel
  | join _ _ h g =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := g
    refine ⟨a+b, ?_⟩
    rw [add_sub_add_comm, ha, hb]
    simp only [boundary, mulVec_add]
    abel

omit [DecidableEq ι] [Fintype ι] in
theorem parts [Nonempty ι] (z : Col ι) : ∃ r t : Col ι, Bag r ∧ Bag t ∧ z = r - t := by
  let r : Col ι := fun i => max (z i) 0 + 1
  let t : Col ι := fun i => max (-z i) 0 + 1
  refine ⟨r, t, ?_, ?_, ?_⟩
  · constructor
    · intro i; unfold r; omega
    intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := congrFun h i
    simp only [r, Pi.zero_apply] at this
    omega
  · constructor
    · intro i; unfold t; omega
    intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := congrFun h i
    simp only [t, Pi.zero_apply] at this
    omega
  funext i
  change z i = max (z i) 0 + 1 - (max (-z i) 0 + 1)
  omega

theorem compare_growing (s : Growing P) (u : Bag x) (v : Bag y) :
    Trade P x y ↔ ∃ z, x - y = boundary P z := by
  refine ⟨boundaries, ?_⟩
  rintro ⟨z, hz⟩
  obtain ⟨i, _⟩ := locate u
  let : Nonempty ι := ⟨i⟩
  obtain ⟨r, t, br, bt, rfl⟩ := parts z
  have h : x + (P *ᵥ r + t) = y + (r + P *ᵥ t) := by
    rw [boundary, mulVec_sub] at hz
    rw [← sub_add_cancel x y, hz]
    abel
  apply cancel_trades s u v (show 0 ≤ r + t from add_nonneg br.1 bt.1)
  refine (Trade.join (.same u.1) ((simultaneous br.1 P).join (.same bt.1))).next ?_
  rw [h]
  exact .join (.same v.1) (.join (.same br.1) (simultaneous bt.1 P).reverse)

theorem comparison (s : Sheet P) (u : Bag x) (v : Bag y) :
    Trade P x y ↔ ∃ z, x - y = boundary P z := compare_growing s.grows u v

end SplitArithmetic
