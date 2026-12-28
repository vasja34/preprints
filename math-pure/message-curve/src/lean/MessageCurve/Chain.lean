module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace MessageCurve

variable {L : Type*} [Lattice L]

def additive (h : L → ℝ) : Prop :=
  ∀ u v, h u + h v = h (u ⊔ v) + h (u ⊓ v)

def super (g : L → ℝ) : Prop :=
  ∀ u v, g u + g v ≤ g (u ⊔ v) + g (u ⊓ v)

def best (h g : L → ℝ) (p : ℝ) (u : L) : Prop :=
  ∀ v, g v - p * h v ≤ g u - p * h u

theorem meet_super (h : L → ℝ) (a : additive h) (m : Monotone h) (b : L) :
    super (fun u => h (b ⊓ u)) := by
  intro u v
  dsimp
  have e := a (b ⊓ u) (b ⊓ v)
  rw [show (b ⊓ u) ⊓ (b ⊓ v) = b ⊓ (u ⊓ v) by simp [inf_left_comm, inf_assoc]] at e
  rw [e]
  gcongr
  exact m (sup_le (inf_le_inf_left b le_sup_left) (inf_le_inf_left b le_sup_right))

theorem weighted_super {ι : Type*} (h : L → ℝ) (a : additive h) (m : Monotone h)
    (s : Finset ι) (q : ι → L) (w : ι → ℝ) (pos : ∀ i ∈ s, 0 ≤ w i) :
    super (fun u => ∑ i ∈ s, w i * h (q i ⊓ u)) := by
  intro u v
  dsimp
  rw [←Finset.sum_add_distrib, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [←mul_add, ←mul_add]
  exact mul_le_mul_of_nonneg_left (meet_super h a m (q i) u v) (pos i hi)

theorem info_super (h k : L → ℝ) (a : additive h)
    (sub : ∀ u v, k (u ⊔ v) + k (u ⊓ v) ≤ k u + k v) :
    super (fun u => h u - k u) := by
  intro u v
  dsimp
  linarith [a u v,sub u v]

theorem join_best (h g : L → ℝ) (a : additive h) (b : super g)
    (p : ℝ) (u v : L) (s : best h g p u) (t : best h g p v) :
    best h g p (u ⊔ v) := by
  intro z
  linarith [s z,t (u ⊓ v), b u v,congrArg (fun x => p*x) (a u v)]

theorem nested (h g : L → ℝ) (a : additive h) (m : StrictMono h) (b : super g)
    (p q : ℝ) (lt : p < q) (u v : L) (s : best h g p u) (t : best h g q v) :
    v ≤ u := by
  by_contra hn
  have hlt : u ⊓ v < v := lt_of_le_of_ne inf_le_right
    (fun e => hn (e ▸ (inf_le_left : u ⊓ v ≤ u)))
  have hpos := mul_pos (sub_pos.mpr lt) (sub_pos.mpr (m hlt))
  linarith [s (u ⊔ v),t (u ⊓ v),b u v,congrArg (fun x => p*x) (a u v)]

theorem layer (h g : L → ℝ) (a : additive h) (b : super g)
    (p : ℝ) (u v z : L) (inc : u ≤ v) (s : best h g p u) :
    g (z ⊓ v) - g (z ⊓ u) ≤ p * (h (z ⊓ v) - h (z ⊓ u)) := by
  have e : (z ⊓ v) ⊓ u = z ⊓ u := by rw [inf_assoc,inf_eq_right.mpr inc]
  have t := b (z ⊓ v) u
  have l := a (z ⊓ v) u
  rw [e] at t l
  linarith [s (z ⊓ v ⊔ u),congrArg (fun x => p*x) l]

theorem intervals (n : ℕ) (r f : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, r j * (f (j+1)-f j) =
    (∑ j ∈ Finset.range n, (r j - r (j+1)) * f (j+1)) +
       r n*f n - r 0*f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,ih]
    ring

theorem replacement (h g : L → ℝ) (a : additive h) (b : super g)
    (n : ℕ) (C : ℕ → L) (r : ℕ → ℝ) (z : L)
    (low : h (z ⊓ C 0) = 0) (start : g (z ⊓ C 0) = 0) (high : z ≤ C n)
    (inc : ∀ j < n, C j ≤ C (j+1)) (opt : ∀ j < n, best h g (r j) (C j))
    (tail : r n = 0) :
    g z ≤ ∑ j ∈ Finset.range n, (r j-r (j+1))*h (z ⊓ C (j+1)) := by
  have k : (∑ j ∈ Finset.range n, (g (z ⊓ C (j+1))-g (z ⊓ C j))) ≤
      ∑ j ∈ Finset.range n, r j*(h (z ⊓ C (j+1))-h (z ⊓ C j)) :=
    Finset.sum_le_sum fun j hj => layer h g a b (r j) _ _ z
      (inc j (Finset.mem_range.mp hj)) (opt j (Finset.mem_range.mp hj))
  have e := intervals n r (fun i => h (z ⊓ C i))
  have e' := Finset.sum_range_sub (fun i => g (z ⊓ C i)) n
  rw [e', e, inf_eq_left.mpr high, start, low, tail] at k
  simpa using k

theorem exact_cost (n : ℕ) (h g r : ℕ → ℝ) (tail : r n = 0) (low : h 0 = 0)
    (start : g 0 = 0) (rise : ∀ j < n, g (j+1)-g j=r j*(h (j+1)-h j)) :
    (∑ j ∈ Finset.range n, (r j-r (j+1))*h (j+1)) = g n := by
  have e := Finset.sum_congr (s₁:=Finset.range n) rfl
    (fun j hj => rise j (Finset.mem_range.mp hj))
  rw [Finset.sum_range_sub, intervals,tail,low,start] at e
  simpa using e.symm

theorem total_weight (n : ℕ) (r : ℕ → ℝ) (tail : r n = 0) :
    1 - r 0 + ∑ i ∈ Finset.range n, (r i-r (i+1)) = 1 := by
  have t := Finset.sum_range_sub r n
  simp only [Finset.sum_sub_distrib] at t ⊢
  linarith

end MessageCurve
