module

public import AbsoluteShtuka.Results.Construction
public import SymplecticTomography.MarkedPaths
public import LocalHilbert.Binary

/-! All steps of the old and new paths live in the respective
generated systems. Independent ranks then give exact translation. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open SymplecticTomography SymplecticTomography.MarkedPaths
open scoped NNReal ENNReal Classical
variable (A : ArithmeticGaussianGeometry)

abbrev Point := {x : A.M.F // Marked A.toGaussianGeometry x}
abbrev On (I : Block) (x : A.M.F) := Supported A.toGaussianGeometry I x

theorem inhabited_point : Nonempty (Point A) :=
  ⟨0, _, ⟨∅, PartitionPath.aeval_iff_elim_inr⟩, A.value_eq_zero_gaussian_geometry⟩

variable {A} {I J : Block} {x y z : A.M.F}

theorem supported_steps (hx : On A I x) (a : ℝ) :
    SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration
        A.F I) Unit (x.step a) := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact .gen ⟨p,a,⟨I,hp⟩,hp,rfl⟩

theorem translated (hx : On A I x) (hy : On A J y) (hz : On A J z) (d : Disjoint I J) :
    dist (x ⊞₂ y) (x ⊞₂ z) = dist y z := by
  have eq := FiniteMassSubmoduleSystem.Indep.dist_identity_sublattice_bot_top_ici_data
    (A.prod.p_eq_zero d)
    (SubmoduleSystem.submodule_system_gt _) (SubmoduleSystem.submodule_system_gt _) A.mass
    (supported_steps hx) (supported_steps hy) (supported_steps hx) (supported_steps hz) rfl
  rw [dist_self,zero_pow (by decide : 2 ≠ 0),zero_add] at eq
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp eq

theorem add_sites (hx : On A I x) (hy : On A J y) (d : Disjoint I J) :
    On A (I ∪ J) (x ⊞₂ y) := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  exact ⟨_,hp.add hq d,A.add _ _ _ _ hp hq d⟩

def inserted (hx : On A I x) (hy : On A J y) (d : Disjoint I J) : Point A :=
  ⟨x ⊞₂ y,by
    obtain ⟨p,hp,he⟩ := add_sites hx hy d
    exact ⟨p,⟨_,hp⟩,he⟩⟩

theorem inserted_dist (hx : On A I x) (hy : On A J y) (hz : On A J z) (d : Disjoint I J) :
    dist (inserted hx hy d) (inserted hx hz d) = dist y z := translated hx hy hz d

theorem inserted_radius {a : Point A} (hx : On A I a.val) (hy : On A J y)
    (d : Disjoint I J) : dist (inserted hx hy d) a = radius y := by
  have e := translated hx hy (origin A.toGaussianGeometry J) d
  rw [box_eq_top] at e
  exact e

def nextSite (I : Block) := I.sup (fun j => j.2) + 1

theorem next_out (I : Block) (i : ℕ) : ((0,nextSite I+i) : MixedAlphabetIndex) ∉ I := by
  intro he
  have ht : nextSite I+i ≤ I.sup (fun j => j.2) :=
    Finset.le_sup (f:=fun j => j.2) he
  unfold nextSite at ht
  omega

def fresh (I : Block) (n : ℕ) : Blocks (Fin n) where
  site i := {((0,nextSite I+i.val) : MixedAlphabetIndex)}
  nonempty _ := Finset.singleton_nonempty _
  separate _ _ h := Finset.disjoint_singleton.mpr fun e =>
    h (Fin.ext (Nat.add_left_cancel (congrArg Prod.snd e)))

/-- An entire flat through the chosen centre, before restricting its radius. -/
theorem flat (a : Point A) (n : ℕ) :
    ∃ f : EuclideanSpace ℝ (Fin n) → Point A, Isometry f ∧ f 0 = a := by
  obtain ⟨p,⟨J,hp⟩,he⟩ := a.property
  have ha : On A J a.val := ⟨p,hp,he⟩
  let b := fresh J n
  let D := (Finset.univ : Finset (Fin n)).toList.toFinset.biUnion b.site
  have hd : Disjoint J D := by
    refine (Finset.disjoint_biUnion_right ..).mpr ?_
    intro i _
    exact Finset.disjoint_singleton_right.mpr (next_out J _)
  let F := axes A.toGaussianGeometry b
  have hv (u : EuclideanSpace ℝ (Fin n)) : On A D (F.embed u) :=
    join _ _ (fun i => u i) _ (Finset.nodup_toList _)
  refine ⟨fun u => inserted ha (hv u) hd,isometry_iff_dist_eq.mpr ?_,?_⟩
  · intro u v
    exact (inserted_dist ha (hv u) (hv v) hd).trans (F.isometry.dist_eq _ _)
  · apply Subtype.ext
    change a.val ⊞₂ F.embed 0 = a.val
    rw [F.origin,box_eq_top]

end LocalHilbert
