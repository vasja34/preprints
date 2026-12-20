module

public import AbsoluteShtuka.Profiles.Torsion

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem AbsoluteShtuka.Realization
open scoped ENNReal
set_option maxHeartbeats 1800000

theorem kernel_injective {R : Type} [CommRing R] (M : SubmoduleSystem.{0} R) (q : R)
    (h : (⊥ : M.Sub Unit).comap (q • (1 : Matrix Unit Unit R)) = ⊥) :
    Function.Injective (fun x : M.W => q • x) := by
  intro x y eq
  change q • x = q • y at eq
  have z : q • (x-y) = 0 := by rw [smul_sub,eq,sub_self]
  have m : (fun _ : Unit => x-y) ∈ ((⊥ : M.Sub Unit).comap (q • (1 : Matrix Unit Unit R))).val := by
    rw [Sub.submodule_system_iff_arithmetic_action,act_identity,arithmetic_action_eq_eval]
    change q • (fun _ : Unit => x-y) = (0 : Unit → M.W)
    funext u; exact z
  rw [h] at m
  change (fun _ : Unit => x-y) = (0 : Unit → M.W) at m
  exact sub_eq_zero.mp (congrFun m ())

theorem regular_vectors {A : ArithmeticGaussianGeometry} {p : Nat.Primes} (h : Regular A p) (q : ℤ) (e : q ≠ 0) :
    Function.Injective (fun x : (localD A p).W => q • x) := by
  intro x y eq
  apply kernel_injective (localD A p) q (h q e)
  exact (int_smul_eq_zsmul (localD A p).mod q x).trans (eq.trans (int_smul_eq_zsmul (localD A p).mod q y).symm)

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
theorem fit_free (r : Set.Icc (0:ℝ) 1) :
    ∃ w : Window (A.pl p).T p, w.B = ⊥ ∧ w.V ≤ w.U ∧
      w.M.rel w.V (w.V.map (disc p)) = ENNReal.ofReal r.val := by
  obtain ⟨S,s⟩ := sample A r
  obtain ⟨b⟩ := uniform_bound A p
  let _ : Fact p.val.Prime := ⟨p.2⟩
  let T := (A.pl p).T
  let X := A.realize p S
  have k : T.IsPure X := (A.isPure_and_localRank_eq_rank p S).1
  have eq := A.map_smul_eq_scale_padicValInt p X k.1 p.val (Int.natCast_ne_zero.mpr p.2.ne_zero)
  rw [padicValInt_self,Nat.cast_one] at eq
  refine ⟨⟨b,b.d.app Unit X,⊥,bot_le⟩,rfl,
    (b.covers X k.1).trans (Sub.n_identity b.U).le,?_⟩
  change b.M.rel (b.d.app Unit X) ((b.d.app Unit X).map (disc p)) = _
  rw [← b.d.app_map,b.iso,disc,eq,← k.2.2 1 zero_le_one,T.rel_inf,← s,← (A.isPure_and_localRank_eq_rank p S).2]
  exact (ENNReal.ofReal_toReal (SubalgebraIsFractionRingCondition.rel_scale_ne_top k.2.1 zero_le_one)).symm

def freeFamily (r : Profile) : Family A := fun l => (fit_free A l (r l)).choose
def regularModel (r : Profile) := Family.result (freeFamily A r)

theorem widths (r : Profile) : Regular (regularModel A r) p ∧
    width (regularModel A r) p = 1 + ENNReal.ofReal (r p).val := by
  obtain ⟨b,v,e⟩ := (fit_free A p (r p)).choose_spec
  exact ⟨regular_survives (A:=Family.rehouse (freeFamily A r))
    ((freeFamily A r p).regular_window b v),
    (width_survives _ p).trans (((freeFamily A r p).width_window b).trans (congrArg (1 + ·) e))⟩

theorem free_distinct (A B : ArithmeticGaussianGeometry) (r s : Profile) (d : r ≠ s) :
    ∃ p, ¬ MeasuredAt (regularModel A r) (regularModel B s) p := by
  by_contra! h
  apply d
  funext p
  apply Subtype.ext
  have e := congrArg ENNReal.toReal (width_forced (h p))
  rw [(widths A p r).2,(widths B p s).2,ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (r p).2.1,
    ENNReal.toReal_ofReal (s p).2.1] at e
  exact add_left_cancel e

#print axioms regular_vectors
#print axioms fit_free
#print axioms regularModel
#print axioms widths
#print axioms free_distinct
end AbsoluteShtuka.Profiles
