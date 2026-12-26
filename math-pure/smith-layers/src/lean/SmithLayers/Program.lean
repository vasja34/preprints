module

public import SmithLayers.Depth
public import SmithLayers.Profile

@[expose] public section
namespace SmithLayers
open Finset
namespace Meter
variable {P : Type*} [Lattice P] [OrderTop P] (m : Meter P)
variable {I : Type*}

/-- The input side of the loop, separate from its lattice semantics. -/
structure Observer (I : Type*) where
  image : I → P
  block : I → I → I
  advance : I → I
  rankCall : I → ℕ
  sum_image : ∀ X Y, image (block X Y) = image X ⊔ image Y
  divide : ∀ X, image (advance X) = m.lift (image X)
  read : ∀ X, rankCall X = m.rank (image X)

variable {m} (o : Observer m I)

def record (X Y : I) (i : ℕ) :=
  (o.rankCall (o.advance^[i] (o.block X Y)),o.rankCall (o.advance^[i] Y))

theorem semantics (X : I) (n : ℕ) :
    o.image (o.advance^[n] X) = m.lift^[n] (o.image X) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',o.divide,ih,Function.iterate_succ_apply']

theorem response (X Y : I) (n : ℕ) :
    record o X Y n = (m.readAt (o.image X ⊔ o.image Y) n,m.readAt (o.image Y) n) := by
  simp only [record,o.read,semantics,o.sum_image,readAt]

def run (X Y : I) : ℕ → ℕ
  | 0 => 0
  | i+1 => run X Y i + ((record o X Y i).1 - (record o X Y i).2)

theorem program_exact (X Y : I) (n : ℕ) :
    run o X Y n = m.thick (o.image X) (o.image Y) n := by
  rw [prefix_exact]
  induction n with
  | zero => simp [run]
  | succ n ih => rw [run,ih,response,sum_range_succ]; rfl

theorem program_index (rel : P → P → ℕ∞)
    (continuity : ∀ X Y, rel X Y = ⨆ N, (m.thick X Y N : ℕ∞)) (X Y : I) :
    rel (o.image X) (o.image Y) = ⨆ N, (run o X Y N : ℕ∞) := by
  simp_rw [program_exact,continuity]

theorem transfer {Q : Type*} [Lattice Q] [OrderTop Q] {t : Meter Q}
    {J : Type*} (v : Observer t J) (f : I → J)
    (s : ∀ X Y, f (o.block X Y) = v.block (f X) (f Y))
    (d : ∀ X, f (o.advance X) = v.advance (f X))
    (r : ∀ X, o.rankCall X = v.rankCall (f X)) (X Y : I) (N : ℕ) :
    m.thick (o.image X) (o.image Y) N = t.thick (v.image (f X)) (v.image (f Y)) N := by
  have h : Function.Semiconj f o.advance v.advance := d
  rw [← program_exact o,← program_exact v]
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [run,ih]
    simp only [record,r,(h.iterate_right n).eq,s]

end Meter

def visible (e i : ℕ) : ℕ := if e ≤ i then 1 else 0
theorem one_coordinate (a b N : ℕ) :
    ∑ i ∈ range N, (visible (min a b) i - visible b i) = min N b - min N (min a b) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold visible
    split_ifs <;> omega

theorem false_stop (n : ℕ) :
    visible (n+1) n - visible (n+2) n = 0 ∧
    visible (n+1) (n+1) - visible (n+2) (n+1) = 1 := by simp [visible]

theorem known_stop {I : Type*} (d : ℕ) (e : I → ℕ) (s : Finset I) (k : ℕ)
    (h : mass d e s (k+1) = mass d e s k + d) :
    ∀ n, k ≤ n → mass d e s n = d*n + ∑ i ∈ s, e i := by
  rw [increment] at h
  have z : (s.filter (fun i => k < e i)).card = 0 := by omega
  intro n hn
  unfold mass
  congr 1
  apply sum_congr rfl
  intro i hi
  apply min_eq_right
  by_contra g
  have h' : i ∈ s.filter (fun i => k < e i) := mem_filter.mpr ⟨hi,by omega⟩
  rw [card_eq_zero.mp z] at h'
  simp at h'
end SmithLayers
