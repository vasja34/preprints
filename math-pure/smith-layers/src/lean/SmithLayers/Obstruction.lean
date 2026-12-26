module

public import SmithLayers.Residues

@[expose] public section

noncomputable section
namespace SmithLayers.Controls

open SmithLayers.Integral SmithLayers.Measure Matrix
variable {B E : Type} [Fintype B] (p : Nat.Primes) (M : Matrix E B ℤ)

def divided (x : Fix p.val M) : E → ℤ :=
  (divide_eq p M (x:=x.val) x.property).choose

theorem divided_mul (x : Fix p.val M) :
    M.mulVec (reps x.val) = (p.val : ℤ) • divided p M x :=
  (divide_eq p M (x:=x.val) x.property).choose_spec

def obstruction (x : Fix p.val M) : Output M (ZMod p.val) :=
  ↑(reduce p.val (divided p M x))

/-- Compute using any integral lift. The result is taken in the residue cokernel. -/
theorem obstruction_on (x : Fix p.val M) (u : B → ℤ) (v : E → ℤ)
    (a : reduce p.val u = x.val) (b : M.mulVec u = (p.val : ℤ) • v) :
    obstruction p M x = ↑(reduce p.val v) := by
  obtain ⟨t,rfl⟩ := agree.mp (a.trans (rep _).symm)
  rw [mulVec_add,mulVec_smul,divided_mul,← smul_add] at b
  rw [obstruction,← cancel_p p b,sum_red,QuotientAddGroup.eq,neg_add_cancel_left]
  exact ⟨reduce p.val t,reduction_action M _ t⟩

def beta : Fix p.val M →+ Output M (ZMod p.val) :=
  AddMonoidHom.mk' (obstruction p M) (by
    intro x y
    rw [obstruction_on p M (x+y) (reps x.val + reps y.val) (divided p M x + divided p M y)
      (by rw [sum_red,rep,rep];rfl) (by rw [mulVec_add,divided_mul,divided_mul,smul_add])]
    rw [sum_red, QuotientAddGroup.mk_add]
    rfl)

theorem beta_zero (x : Fix p.val M) :
    beta p M x = 0 ↔ ∃ z : B → ℤ, reduce p.val z = x.val ∧ reduce (p.val^2) (M.mulVec z) = 0 := by
  change obstruction p M x = 0 ↔ _
  constructor
  · rw [obstruction,QuotientAddGroup.eq_zero_iff]
    rintro ⟨u,h⟩
    have a : reduce p.val (M.mulVec (reps u)) = reduce p.val (divided p M x) := by
      rw [← reduction_action,rep]; exact h
    obtain ⟨w,v⟩ := agree.mp a
    refine ⟨reps x.val - (p.val : ℤ) • reps u,?_,?_⟩
    · rw [← rep x.val,agree]
      exact ⟨-reps u, by rw [rep,smul_neg,sub_eq_add_neg]⟩
    · rw [vanishes,mulVec_sub,mulVec_smul,divided_mul,v,smul_add,sub_add_cancel_left]
      exact ⟨-w,by rw [Nat.cast_pow,sq,mul_smul,smul_neg,smul_neg]⟩
  rintro ⟨z,a,b⟩
  obtain ⟨w,u⟩ := (vanishes _ _).mp b
  rw [Nat.cast_pow,sq,mul_smul] at u
  rw [obstruction_on p M x _ _ a u,(vanishes _ _).mpr ⟨w,rfl⟩,QuotientAddGroup.mk_zero]

end SmithLayers.Controls
