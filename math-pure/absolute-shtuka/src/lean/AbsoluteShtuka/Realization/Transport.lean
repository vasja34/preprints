module

public import AbsoluteShtuka.Realization.Synthesis

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Realization
open AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Query ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice ArithmeticProofFramework.FiniteMassSubmoduleSystem UniformSpace
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
variable {A : ArithmeticGaussianGeometry} {p : Nat.Primes} {ι κ : Type} [Fintype ι] [Fintype κ]
variable (h : FixedRanks A)

theorem rank_dist (x : (A.res p).M.Sub ι) :
    dist (⊥ : (A.res p).M.Sub ι) x = rank (M := (A.res p).M) x := by
  change rankDistance (L := (A.res p).M.Sub ι) ⊥ x = _
  rw [RealValuedLattice.rank_distance_of_le bot_le, sub_card_eq, sub_card_eq, FiniteMassSubmoduleSystem.rank_bot, sub_zero]

include h in
theorem rank_action (x : C A p ι) :
    rank (M := (A.res p).M) (realize (phi h p ι x)) =
    rank (M := (A.res p).M) (realize x) := by
  obtain ⟨o,ho,fo⟩ := fixed (p:=p) h (⊥ : A.M.Sub ι)
  rw [ArithmeticGaussianGeometry.red_eq_bot] at ho
  have i := iso_real (A:=A) (p:=p) (ι:=ι)
  rw [← rank_dist (A:=A) (p:=p),← rank_dist (A:=A) (p:=p), ← ho,
    i.dist_eq, i.dist_eq, ← fo, (iso_phi h (p:=p) (ι:=ι)).dist_eq, fo]

theorem metric_order {L : Type*} [Lattice L] [RealValuedLattice L] (x y : L) :
    x ≤ y ↔ dist x y = val y - val x := by
  refine ⟨rank_distance_of_le,fun e => a_le_b ?_⟩
  change rankDistance x y = _ at e
  linarith [rank_distance_eq_rel_add_rel x y, sub_eq_rel x y]

include h in
theorem order_action (x y : C A p ι) :
    realize (phi h p ι x) ≤ realize (phi h p ι y) ↔ realize x ≤ realize y := by
  have i := iso_real (A:=A) (p:=p) (ι:=ι)
  rw [metric_order,metric_order,i.dist_eq,i.dist_eq,(iso_phi h (p:=p) (ι:=ι)).dist_eq]
  simp only [sub_card_eq,rank_action h]

variable (t : Matrix κ ι (AlgebraicClosureZMod p))
def post (q : Query A p ι) : Query A p κ := {q with out := t * q.out}

theorem post_value (q : Query A p ι) : (post t q).value = q.value.map t :=
  (SubmoduleSystem.Sub.h_identity t q.out _).symm

omit [Fintype κ] in
theorem post_twist (q : Query A p ι) : (post t q).twist = post (t.map (sigma p)) q.twist := by
  have e : (t * q.out).map (fun a => a ^ p.val) =
      t.map (sigma p) * q.out.map (fun a => a ^ p.val) := Matrix.map_mul (f:=sigma p)
  simp only [twist,post,e]
  rfl

def coreMap (x : Core A p ι) : Core A p κ := by
  refine ⟨x.val.map t, ?_⟩
  obtain ⟨q,rfl⟩ := presentation x
  exact ⟨post t q,post_value t q⟩

theorem core_point (q : Query A p ι) : coreMap t (point q) = point (post t q) :=
  Subtype.ext (post_value t q).symm

theorem lip_core : LipschitzWith 1 (coreMap (A:=A) t) :=
  LipschitzWith.mk_one fun x y => rank_distance_image_le (M:=(A.res p).M) t x.val y.val

def image : C A p ι → C A p κ := Completion.map (coreMap t)
theorem image_coe (x : Core A p ι) : image t (x : C A p ι) = (coreMap t x : C A p κ) :=
  Completion.map_coe (lip_core (A:=A) t).uniformContinuous x

theorem image_cont : Continuous (image (A:=A) t) := Completion.continuous_map

theorem image_actual (x : C A p ι) : realize (image t x) = (realize x).map t := by
  have c : LipschitzWith 1 (SubmoduleSystem.Sub.map (M:=(A.res p).M.toSubmoduleSystem) t) :=
    LipschitzWith.mk_one (rank_distance_image_le (M:=(A.res p).M) t)
  have i := iso_real (A:=A) (p:=p) (ι:=ι)
  have k := iso_real (A:=A) (p:=p) (ι:=κ)
  refine congrFun (Completion.ext (k.continuous.comp (image_cont (A:=A) t))
    (c.continuous.comp i.continuous) ?_) x
  intro z
  simp only [Function.comp_apply,image_coe,realize_coe]
  rfl

include h in
theorem coefficient_action (x : C A p ι) :
    phi h p κ (image t x) = image (t.map (sigma p)) (phi h p ι x) := by
  refine congrFun (Completion.ext
    ((iso_phi h (p:=p) (ι:=κ)).continuous.comp (image_cont (A:=A) t))
    ((image_cont (A:=A) (t.map (sigma p))).comp (iso_phi h (p:=p) (ι:=ι)).continuous) ?_) x
  intro z
  obtain ⟨q,rfl⟩ := presentation z
  simp only [Function.comp_apply,image_coe,core_point,on_query,post_twist]

#print axioms rank_action
#print axioms order_action
#print axioms post_twist
#print axioms lip_core
#print axioms image_actual
#print axioms coefficient_action
end AbsoluteShtuka.Realization
