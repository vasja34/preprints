module

public import SmithEntropy.Profile

@[expose] public section
noncomputable section

/-! The one-cell changes that preserve the whole set of promises. Depth k+1 is stored at k. -/

namespace SmithEntropy.Layers

open Function Finset
variable {B r : ℕ} {x y : Profile}
variable {p : Prime} {k : ℕ} {q : Query} {S : Finset Query}

def ceiling (r : ℕ) (x : Profile) (p : Prime) : ℕ → ℕ
  | 0 => r
  | k+1 => x (p,k)

def Corner (B r : ℕ) (x : Profile) (q : Query) : Prop :=
  x (q.1,q.2+1) < x q ∨
  (x q < ceiling r x q.1 q.2 ∧ order B x * q.1.val ≤ B)

def raiseCell (x : Profile) (q : Query) : Profile := update x q (x q + 1)
def lowerCell (x : Profile) (q : Query) : Profile := update x q (x q - 1)

theorem cost_inc (h : x ≤ y) (s : Finset Query) : cost x s ≤ cost y s :=
  prod_le_prod fun i _ => Nat.pow_le_pow_right i.1.property.pos (h i)

theorem Valid.cost_le (h : Valid B r x) (s : Finset Query) :
    cost x s ≤ order B x := order_of_support (fun _ e => h.outside e) s

theorem price_of_cell (x : Profile) (hq : q ∈ S) :
    cost (raiseCell x q) S = cost x S * q.1.val := by
  unfold cost
  rw [← prod_erase_mul _ _ hq,← prod_erase_mul S (charge x) hq]
  have z : ∏ t ∈ S.erase q, charge (raiseCell x q) t =
      ∏ t ∈ S.erase q, charge x t :=
    prod_congr rfl (fun i hi => by simp [charge,raiseCell,(mem_erase.mp hi).1])
  rw [z,mul_assoc]
  simp [charge,raiseCell,pow_succ]

theorem Valid.raise (h : Valid B r x) (space : x (p,k) < ceiling r x p k)
    (funds : order B x * p.val ≤ B) : Valid B r (raiseCell x (p,k)) := by
  have a : ceiling r x p k ≤ r := by
    cases k with
    | zero => exact le_rfl
    | succ i => exact h.width (p,i)
  refine ⟨fun i => ?_, fun t i j ij => ?_, fun s => ?_⟩
  · by_cases u : i = (p,k)
    · subst i;simpa [raiseCell] using space.trans_le a
    · simpa [raiseCell,u] using h.width i
  · by_cases e : (t,j) = (p,k)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rcases ij.eq_or_lt with rfl|ne
      · exact le_rfl
      rw [raiseCell,update_self,update_of_ne (by simp [ne.ne] : (t,i) ≠ (t,j))]
      refine Nat.succ_le_of_lt (lt_of_lt_of_le space ?_)
      cases j with
      | zero => omega
      | succ n => exact h.down t (Nat.le_of_lt_succ ne)
    · simp only [raiseCell,update_of_ne e]
      apply (h.down t ij).trans
      rw [update_apply]
      split
      · rename_i hh;rw [hh];omega
      · exact le_rfl
  · refine (cost_mono _ (subset_insert (p,k) s)).trans ?_
    rw [price_of_cell x (mem_insert_self _ _)]
    exact (Nat.mul_le_mul_right _ (h.cost_le _)).trans funds

theorem Valid.lower (h : Valid B r x) (drop : x (p,k+1) < x (p,k)) :
    Valid B r (lowerCell x (p,k)) := by
  have sub : lowerCell x (p,k) ≤ x := by
    intro i
    rw [lowerCell,update_apply]
    split
    · rename_i hh;subst i;exact Nat.sub_le _ _
    · exact le_rfl
  refine ⟨fun i => (sub i).trans (h.width i), fun t i j ij => ?_,
    fun s => (cost_inc sub s).trans (h.budget s)⟩
  by_cases e : (t,i) = (p,k)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rcases ij.eq_or_lt with rfl|ne
    · exact le_rfl
    refine (sub _).trans ((h.down t (show i+1 ≤ j from ne)).trans ?_)
    rw [lowerCell,update_self]
    omega
  · apply (sub _).trans ((h.down t ij).trans ?_)
    rw [lowerCell,update_of_ne e]

end SmithEntropy.Layers
