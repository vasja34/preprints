module

-- Stream realization adapted from the authors’ earlier vector construction.
public import UnaryHeights.Realization.Carriers

@[expose] public section

noncomputable section
namespace StreamModel.Carriers
open RankConstruction RankConstruction.Hull ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem Arithmetic.AllDegreesForm
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
set_option maxHeartbeats 700000
variable (p : Nat.Primes)

def fx : W p → W p := operator canon p
def operate : (W p → W p) → W p → W p := fun z b => fx p (z b)

theorem bijective : Function.Bijective (operate p) := by
  have h : Function.Bijective (fx p) := (semilinear canon p).1
  constructor
  · exact fun _ _ e => funext fun i => h.injective (congrFun e i)
  · intro y
    choose x a using fun i => h.surjective (y i)
    exact ⟨x,funext a⟩

abbrev big (ι : Type) := (larger.res p).M.Sub ι
def comparison (ι : Type) [Fintype ι] : bundle p ι ≃o big p ι := toRows p ι
def action (ι : Type) [Fintype ι] : big p ι ≃o big p ι :=
  ((comparison p ι).symm.trans (Phi p ι)).trans (comparison p ι)

theorem left {ι} [Fintype ι] (X : bundle p ι) :
    action p ι (comparison p ι X) = comparison p ι (Phi p ι X) := by
  unfold action
  rw [OrderIso.trans_apply,OrderIso.trans_apply,OrderIso.symm_apply_apply]

theorem metric {ι} [Fintype ι] (X Y : bundle p ι) :
    dist (comparison p ι X) (comparison p ι Y) = dist X Y := (aligned p).rank_distance_app X Y

theorem translated_distance {ι} [Fintype ι] (X Y : big p ι) : dist (action p ι X) (action p ι Y) = dist X Y := by
  obtain ⟨U,rfl⟩ := (comparison p ι).surjective X
  obtain ⟨V,rfl⟩ := (comparison p ι).surjective Y
  rw [left,left,metric,metric,StreamModel.length]

theorem on_red {ι} [Fintype ι] (S : larger.M.Sub ι) :
    action p ι (larger.red p S) = larger.red p S :=
  (left p (omegaPrime.red p S)).trans (congrArg (comparison p ι) (fixes_reductions p S))

theorem mat {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (AlgebraicClosureZMod p)) (X : big p ι) :
    action p κ (X.map t) = (action p ι X).map (t.map (sigma p)) := by
  obtain ⟨U,rfl⟩ := (comparison p ι).surjective X
  have ap {i j} [Fintype i] [Fintype j] (s : Matrix j i (AlgebraicClosureZMod p)) (Y : bundle p i) :
      (comparison p i Y).map s = comparison p j (Y.map s) := ((forward p).app_map _ _).symm
  rw [ap,left,left,StreamModel.natural,ap]

theorem on_vectors {ι} [Fintype ι] (X : big p ι) (z : ι → W p → W p) :
    (fun i => operate p (z i)) ∈ (action p ι X).val ↔ z ∈ X.val := by
  obtain ⟨U,rfl⟩ := (comparison p ι).surjective X
  rw [left]
  exact (rows p (Phi p ι U) (fun i => operate p (z i))).trans
    ((forall_congr' fun b => implemented p U (fun i => z i b)).trans (rows p U z).symm)

theorem vector : VectorFrobenius larger p := by
  obtain ⟨_,a,s⟩ := semilinear canon p
  exact ⟨operate p,bijective p,fun x y => funext fun i => a (x i) (y i),
    fun c x => funext fun i => s c (x i),action p,fun _ _ => Isometry.of_dist_eq (translated_distance p),
    fun _ _ => on_red p,fun _ _ _ _ => mat p,fun _ _ => on_vectors p⟩

theorem reaches : Covers omegaPrime larger p := by
  refine ⟨forward p,⟨aligned p,fun _ _ S => ⟨S,rfl⟩,fun x a => ⟨x,a,rfl⟩,?_⟩,fun i _ => cover p i⟩
  exact fun g => ⟨g,fun _ _ U => (on_move p g U).symm⟩

theorem returns : Covers larger omegaPrime p := by
  refine ⟨back p,⟨?_,?_,?_,?_⟩,fun _ _ U => ⟨_,round p U⟩⟩
  · intro i _ X
    obtain ⟨U,rfl⟩ := cover p i X
    erw [round p U]
    exact (aligned p i U).symm
  · intro i _ S
    exact ⟨S,round p (omegaPrime.red p S)⟩
  · intro x a
    exact ⟨x,a,round p (((omegaPrime.res p).F x).step a)⟩
  · intro g
    refine ⟨g,?_⟩
    intro i _ X
    obtain ⟨U,rfl⟩ := cover p i X
    change (back p).app i ((move p g).app i ((send p).app i U)) =
      ((B p).act.hom g).app i ((back p).app i ((send p).app i U))
    rw [on_move,round,round]

theorem dense_large : Generated larger p := by
  obtain ⟨_,h,s⟩ := reaches p
  exact transports h s (StreamModel.generated p)

theorem different (f : (omegaPrime.res p).M.W → (larger.res p).M.W) : ¬ Function.Surjective f := by
  intro h
  have pos : ∃ v : W p, v ≠ 0 := by
    by_contra! all_zero
    have collapse : (⊤ : (B p).M.Sub Unit) = ⊥ :=
      bot_unique (fun x _ => funext fun i => all_zero (x i))
    have m : FiniteMassSubmoduleSystem.rank (M := (B p).M) (⊤ : (B p).M.Sub Unit) = 1 := (B p).mass
    rw [collapse,FiniteMassSubmoduleSystem.rank_bot] at m
    exact zero_ne_one m
  obtain ⟨w,hw⟩ := pos
  let g : W p → W p → W p := f
  have hg : Function.Surjective g := h
  obtain ⟨y,b⟩ := hg (fun z => g z z + w)
  have k : g y y + w = g y y := (congrFun b y).symm
  exact hw (add_left_cancel (k.trans (add_zero _).symm))

theorem two_presentations :
    FixedRanks omegaPrime ∧ FixedRanks larger ∧
    omegaPrime.toGaussianGeometry = larger.toGaussianGeometry ∧ omegaPrime.pl = larger.pl ∧
    ∀ q : Nat.Primes, Generated omegaPrime q ∧ Generated larger q ∧
      VectorFrobenius omegaPrime q ∧ VectorFrobenius larger q ∧ Covers omegaPrime larger q ∧
      Covers larger omegaPrime q ∧
      ∀ f : (omegaPrime.res q).M.W → (larger.res q).M.W, ¬ Function.Surjective f :=
  ⟨StreamModel.omega_valid,omega_valid,rfl,rfl,fun q =>
    ⟨StreamModel.generated q,dense_large q,lift_all q,vector q,reaches q,returns q,different q⟩⟩

end StreamModel.Carriers
