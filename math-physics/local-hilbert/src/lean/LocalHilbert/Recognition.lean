module

public import LocalHilbert.Cuts

/-! Membership from distances to a supplied signed frame. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open SymplecticTomography SymplecticTomography.MarkedPaths
open scoped NNReal ENNReal Classical
variable (A : ArithmeticGaussianGeometry)
variable {α X : Type} [DecidableEq α] [Fintype α] [MetricSpace X] [RadialMetricAction X]
  [IsCompleteCAT0 X]

def balances (F : SignedAxes α X) (z : X) :=
  ∀ i, conePairing z (F.pos i) + conePairing z (F.neg i) = 0

def coefficients (F : SignedAxes α X) (z : X) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 fun i => conePairing z (F.pos i)

def residual (F : SignedAxes α X) (z : X) := radius z ^ 2 - ∑ i, conePairing z (F.pos i) ^ 2

variable {F : SignedAxes α X} {z : X}

theorem mixed (h : balances F z) (a : EuclideanSpace ℝ α) :
    conePairing z (F.embed a) = ∑ i, coefficients F z i * a i := by
  suffices ∀ l : List α, l.Nodup → conePairing z (F.assemble (fun i => a i) l) =
      ∑ i ∈ l.toFinset, coefficients F z i * a i by
    simpa [SignedAxes.embed] using this Finset.univ.toList (Finset.nodup_toList _)
  intro l hl
  induction l with
  | nil => simp [SignedAxes.assemble]
  | cons j l ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hl
    rw [SignedAxes.assemble,F.add_part _ z j _ (F.compatible j _ _) (h j),ih hn,
      List.toFinset_cons,Finset.sum_insert (by simpa using hj),add_comm,mul_comm (a j)]
    rfl

theorem remainder (h : balances F z) :
    dist z (F.embed (coefficients F z)) ^ 2 = residual F z := by
  rw [integrable_on_eq_ioi,← matrix_eq_pow (F.embed _),F.pairing,mixed h]
  simp only [residual,pow_two,coefficients,WithLp.ofLp_toLp]
  ring

theorem nearest (h : balances F z) (a : EuclideanSpace ℝ α) :
    dist z (F.embed a)^2 = residual F z + dist (coefficients F z) a ^ 2 := by
  rw [← remainder h,← F.isometry.dist_eq (coefficients F z) a,
    integrable_on_eq_ioi,integrable_on_eq_ioi,integrable_on_eq_ioi,
    ← matrix_eq_pow (F.embed (coefficients F z)),mixed h,mixed h,F.pairing,F.pairing]
  ring

theorem criterion (F : SignedAxes α X) (z : X) :
    z ∈ Set.range F.embed ↔ balances F z ∧ residual F z = 0 := by
  constructor
  · rintro ⟨a,rfl⟩
    have h : balances F (F.embed a) := fun i => F.compatible i _ _
    have he : coefficients F (F.embed a) = a := by
      ext i
      exact F.readback a i
    refine ⟨h,?_⟩
    rw [← remainder h,he,dist_self,zero_pow two_ne_zero]
  · rintro ⟨h,hz⟩
    exact ⟨_, (dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
      ((remainder h).trans hz))).symm⟩

theorem recognize (p : Nat.Primes) (E : SignedAxes α A.M.F) (x : A.M.F) :
    x ∈ Set.range E.embed ↔
      (∀ i, dot A p x (E.pos i) + dot A p x (E.neg i) = 0) ∧
      intrinsic A p x 0 ^ 2 = ∑ i, dot A p x (E.pos i) ^ 2 := by
  simp only [dot_eq,intrinsic_eq,criterion,balances,residual,sub_eq_zero,radius]

end LocalHilbert
