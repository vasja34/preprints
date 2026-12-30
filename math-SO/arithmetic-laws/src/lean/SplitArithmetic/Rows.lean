import SplitArithmetic.Arity

/-! Distinct siblings without a density estimate. Every vector of total
divisible by h is the difference of two words of h-element rows. -/
namespace SplitArithmetic.Build
open Finset
variable {ι : Type} [DecidableEq ι] {h : ℕ}

abbrev Row (ι : Type) (h : ℕ) := {v : Finset ι // v.card = h}
abbrev Rows (ι : Type) (h : ℕ) := List (Row ι h)

def block (v : Finset ι) : Col ι := ∑ i ∈ v, piece i

def pile (w : Rows ι h) : Col ι := (w.map fun s => block s.val).sum

theorem pile_append (w v : Rows ι h) : pile (w++v) = pile w + pile v := by
  simp [pile]

theorem pile_cons (x : Row ι h) (w : Rows ι h) :
    pile (x::w) = block x.val + pile w := by simp [pile]

def differences (ι : Type) [DecidableEq ι] (h : ℕ) : AddSubgroup (Col ι) where
  carrier := {x | ∃ v w : Rows ι h, x = pile v - pile w}
  zero_mem' := ⟨[],[],(sub_self _).symm⟩
  neg_mem' := by
    rintro _ ⟨v,w,rfl⟩
    exact ⟨w,v,neg_sub _ _⟩
  add_mem' := by
    rintro _ _ ⟨v,w,rfl⟩ ⟨a,b,rfl⟩
    exact ⟨v++a,w++b,by rw [pile_append,pile_append];abel⟩

theorem one_row (x : Row ι h) : block x.val ∈ differences ι h :=
  ⟨[x],[],by simp [pile]⟩

variable [Fintype ι]

theorem avoid_two (p : 0 < h) (g : h < Fintype.card ι) (a b : ι) :
    ∃ v : Finset ι, v.card = h-1 ∧ a ∉ v ∧ b ∉ v := by
  have e : h-1 ≤ (univ \ ({a,b}:Finset ι)).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have k := card_insert_le a {b}
    rw [card_singleton] at k
    omega
  obtain ⟨v,u,m⟩ := exists_subset_card_eq e
  exact ⟨v,m,fun t => (mem_sdiff.mp (u t)).2 (by simp),
    fun t => (mem_sdiff.mp (u t)).2 (by simp)⟩

theorem exchange (p : 0 < h) (g : h < Fintype.card ι) (a b : ι) :
    piece a - piece b ∈ differences ι h := by
  obtain ⟨v,u,m,n⟩ := avoid_two p g a b
  have r := one_row (h:=h) (ι:=ι) ⟨insert a v,by rw [card_insert_of_notMem m,u];omega⟩
  have t := one_row (h:=h) (ι:=ι) ⟨insert b v,by rw [card_insert_of_notMem n,u];omega⟩
  simpa [block,sum_insert m,sum_insert n] using (differences ι h).sub_mem r t

theorem difference_criterion (p : 0 < h) (g : h < Fintype.card ι) (x : Col ι)
    (v : (h:ℤ) ∣ size x) : x ∈ differences ι h := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (p.trans g)
  obtain ⟨s,_,c⟩ := exists_subset_card_eq
    (show h ≤ (univ:Finset ι).card by rw [card_univ];exact g.le)
  let H := differences ι h
  have y : block s - (h:ℤ) • piece a ∈ H := by
    have k := H.sum_mem (t:=s) (fun i _ => exchange p g i a)
    rwa [sum_sub_distrib, sum_const,c,← natCast_zsmul] at k
  have z : (h:ℤ) • piece a ∈ H := by
    have l := H.sub_mem (one_row (h:=h) (ι:=ι) ⟨s,c⟩) y
    rwa [sub_sub_cancel] at l
  have f : x - size x • piece a ∈ H := by
    have k := H.sum_mem (t:=univ) (fun i _ => H.zsmul_mem (exchange p g i a) (x i))
    simp only [smul_sub,sum_sub_distrib,← sum_smul] at k
    have l : ∑ i, x i • piece i = x := by
      refine Eq.trans (sum_congr rfl ?_) (univ_sum_single x)
      intro i _
      rw [piece, ← Pi.single_smul', smul_eq_mul,mul_one]
    rwa [l] at k
  obtain ⟨b,e⟩ := v
  rw [e,mul_comm,← smul_smul] at f
  have m := H.add_mem f (H.zsmul_mem z b)
  rwa [sub_add_cancel] at m

end SplitArithmetic.Build
