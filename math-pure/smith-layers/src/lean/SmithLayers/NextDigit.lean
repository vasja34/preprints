module

public import SmithLayers.Obstruction

@[expose] public section

noncomputable section
namespace SmithLayers.Controls

open SmithLayers.Integral SmithLayers.Measure Matrix
variable {B E : Type} [Fintype B] (p : Nat.Primes) (M : Matrix E B ℤ)

def down (x : Fix (p.val^2) M) : Fix p.val M :=
  ⟨reduce p.val (reps x.val), by
    have t : reduce (p.val^2) (M.mulVec (reps x.val)) = 0 := by
      rw [← reduction_action,rep]
      exact x.property
    obtain ⟨w,d⟩ := (vanishes _ _).mp t
    change act M (reduce _ _) = 0
    rw [reduction_action,vanishes,d,Nat.cast_pow,sq,mul_smul]
    exact ⟨_,rfl⟩⟩

theorem down_on (x : Fix (p.val^2) M) (z : B → ℤ) (e : reduce (p.val^2) z = x.val) :
    (down p M x).val = reduce p.val z := by
  change reduce p.val (reps x.val) = _
  obtain ⟨u,hu⟩ := agree.mp ((rep x.val).trans e.symm)
  rw [Nat.cast_pow,sq (p.val : ℤ),mul_smul] at hu
  exact agree.mpr ⟨_,hu⟩

def projection : Fix (p.val^2) M →+ Fix p.val M :=
  AddMonoidHom.mk' (down p M) (by
    intro x y
    apply Subtype.ext
    rw [down_on p M (x+y) (reps x.val + reps y.val) (by rw [sum_red,rep,rep];rfl),sum_red]
    rfl)

theorem exact_lift : (projection p M).range = (beta p M).ker := by
  ext x
  rw [AddMonoidHom.mem_ker,beta_zero]
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨reps u.val,rfl,?_⟩
    rw [← reduction_action,rep]
    exact u.property
  rintro ⟨z,h,t⟩
  let u : Fix (p.val^2) M := ⟨reduce _ z, by rw [← reduction_action] at t; exact t⟩
  exact ⟨u,Subtype.ext ((down_on p M u z rfl).trans h)⟩

theorem shift {u v : E → ℤ} :
    reduce (p.val^2) ((p.val : ℤ) • u) = reduce (p.val^2) ((p.val : ℤ) • v) ↔
      reduce p.val u = reduce p.val v := by
  rw [agree,agree,Nat.cast_pow,sq]
  apply exists_congr
  intro t
  rw [mul_smul,← smul_add]
  exact ⟨cancel_p p,congrArg _⟩

theorem shift_zero (u : E → ℤ) :
    reduce (p.val^2) ((p.val : ℤ) • u) = 0 ↔ reduce p.val u = 0 := by
  have z (k : ℕ) : reduce k (0 : E → ℤ) = 0 := by ext; simp [reduce]
  simpa only [smul_zero,z] using (shift p (u:=u) (v:=0))

end SmithLayers.Controls
