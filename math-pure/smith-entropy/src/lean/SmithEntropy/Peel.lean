module

public import SmithEntropy.Tree

@[expose] public section
noncomputable section

/-! Peel the first layer at one prime. Every subsequent address there shifts by one, and the first reply is retained in the output. -/

namespace SmithEntropy.Layers

open Function Finset
variable {B r : ℕ} {x y : Profile}

def shift (p : Prime) (q : Query) : Query :=
  if q.1 = p then (p,q.2+1) else q

def put (p : Prime) (a : ℕ) (y : Profile) : Profile := fun q =>
  if q.1 = p then (if q.2 = 0 then a else y (p,q.2-1)) else y q

theorem restore (p : Prime) (x : Profile) : put p (x (p,0)) (x ∘ shift p) = x := by
  ext1 ⟨q,k⟩
  by_cases h : q = p
  · subst q; cases k <;> simp [put,shift]
  · simp [put,shift,h]

theorem one_to_one (p : Prime) : Injective (shift p) := by
  rintro ⟨q,k⟩ ⟨l,j⟩ e
  by_cases a : q = p <;> by_cases b : l = p <;> simp [shift,a,b] at e <;> grind

theorem fresh (p : Prime) (s : Finset Query) : (p,0) ∉ s.image (shift p) := by
  intro e
  obtain ⟨⟨q,k⟩,_,h⟩ := mem_image.mp e
  by_cases a : q = p <;> simp [a,shift] at h

theorem peel (x : Profile) (p : Prime) (s : Finset Query) :
    cost x (insert (p,0) (s.image (shift p))) =
      p.val ^ x (p,0) * cost (x ∘ shift p) s := by
  rw [cost,prod_insert (fresh p s),prod_image (one_to_one p).injOn]
  apply congrArg (p.val ^ x (p,0) * ·)
  apply prod_congr rfl
  rintro ⟨q,k⟩ _
  by_cases h : q = p <;> simp [charge,shift,h]

theorem affordable (h : Valid B r x) (p : Prime) :
    Valid (B / p.val ^ x (p,0)) r (x ∘ shift p) := by
  refine ⟨fun _ => h.width _,?_,?_⟩
  · intro l i k e
    by_cases a : l = p
    · subst l; simp [shift]; exact h.down _ (Nat.succ_le_succ e)
    · simpa [shift,a] using h.down l e
  · intro s
    rw [Nat.le_div_iff_mul_le (pow_pos p.property.pos _),mul_comm,←peel]
    exact h.budget _

def From (a : ℕ) (x : Profile) : Prop := ∀ q, q.1.val < a → x q = 0

def pool (B a : ℕ) := (primes B).filter (fun p => a ≤ p.val)

@[simp] theorem in_pool {a : ℕ} (p : Prime) :
    p ∈ pool B a ↔ p.val ≤ B ∧ a ≤ p.val := by simp [pool]

theorem Valid.in_pool_of_pos {a : ℕ} (h : Valid B r x) (f : From a x)
    {q : Query} (hq : 0 < x q) : q.1 ∈ pool B a := by
  rw [in_pool]
  exact ⟨(one_layer _ _).trans ((mem_grid _).mp (h.visible hq)),
    le_of_not_gt (fun bad => hq.ne' (f _ bad))⟩

def advance (a : ℕ) (p : Prime) (reply : ℕ) := if reply = 0 then p.val+1 else a

theorem lower_after {a : ℕ} (h : Valid B r x) (f : From a x)
    (p : Prime) (least : ∀ t ∈ pool B a, p ≤ t) :
    From (advance a p (x (p,0))) (x ∘ shift p) := by
  rintro ⟨q,k⟩ hq
  by_contra ne
  have e : (shift p (q,k)).1 = q := by by_cases m : q = p <;> simp [shift,m]
  have k0 := h.in_pool_of_pos f (q:=shift p (q,k)) (Nat.pos_of_ne_zero ne)
  rw [e] at k0
  have m : p.val ≤ q.val := least q k0
  have k1 := ((in_pool _).mp k0).2
  change q.val < advance a p (x (p,0)) at hq
  unfold advance at hq
  split at hq
  · rename_i z
    have l : p = q := Subtype.ext (by omega)
    subst q; simp [shift] at ne
    exact ne (Nat.eq_zero_of_le_zero ((h.down p (Nat.zero_le (k+1))).trans z.le))
  · omega

end SmithEntropy.Layers
