module

-- Gaussian laws in a field presentation.
public import AbsoluteShtuka.Construction.Assembly

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Laws
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RadialMetricAction MeasureTheory
open scoped NNReal BigOperators

abbrev Path := PartitionPath MixedAlphabetIndex
abbrev Support := Finset MixedAlphabetIndex

def On (x : Path) (I : Support) : Prop :=
  Monotone x ∧ (Set.range x).Finite ∧
  (∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) ∧
  (∃ t, x t = ⊥) ∧ (∃ t, x t = ⊤) ∧
  (∀ t, 0 < t → coordinatePartition I ≤ x t) ∧ (∀ t, t ≤ 0 → x t = (x t ⊔ coordinatePartition I) ⊓ outsidePartition I)

theorem on_iff (x : Path) (I : Support) : On x I ↔ x.IsFiltrationOn I := by
  constructor
  · rintro ⟨m,f,l,a,b,p,n⟩
    exact ⟨m,f,l,a,b,p,n⟩
  · rintro ⟨m,f,l,a,b,p,n⟩
    exact ⟨m,f,l,a,b,p,n⟩

def Admissible (x : Path) := ∃ I, On x I
theorem eligible (x : Path) : Admissible x ↔ x.IsFinitelySupportedFiltration := exists_congr fun I => on_iff x I

def quantile (x : Path) (I : Support) (h : ℝ) : ℝ :=
  sSup {t | h ≤ partitionEntropy I (x t ⊔ coordinatePartition I)}

def covariance (I : Support) (x y : Path) : ℝ :=
  ∫ h in (0 : ℝ)..partitionEntropy I (coordinatePartition I), quantile x I h * quantile y I h

def gaussianTail (u v w a b : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
    {z | a ≤ u * z.1 ∧ b ≤ v * z.1 + w * z.2}

theorem factor {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b^2 ≤ a*c) :
    ∃ u v w : ℝ, u^2 = a ∧ u*v = b ∧ v^2+w^2 = c := by
  rcases ha.eq_or_lt with e | e
  · rw [← e, zero_mul] at h
    have hb : b = 0 := by nlinarith
    exact ⟨0,0,√c,by simp [← e],by simp [hb],by simp [Real.sq_sqrt hc]⟩
  have hu := Real.sqrt_pos.mpr e
  have ha' := Real.sq_sqrt ha
  have hv : (b / √a)^2 ≤ c := by
    rw [div_pow,ha',div_le_iff₀ e,mul_comm c]
    exact h
  exact ⟨√a,b / √a,√(c - (b / √a)^2),ha',mul_div_cancel₀ _ hu.ne',
    by rw [Real.sq_sqrt (sub_nonneg.mpr hv)]; ring⟩

structure FieldData (K : Type) [Field K] where
  M : FiniteMassSubmoduleSystem.{0} K
  F : Path → M.F
  act : SubmoduleSystem.Action (renamingGroup MixedAlphabetIndex) M.toSubmoduleSystem

variable {K : Type} [Field K]

def dataOf (B : GaussianGeometry K) : FieldData K := ⟨B.M,B.F,B.act⟩
def overlap (B : FieldData K) (x y : Path) (a b : ℝ) :=
  rank (M := B.M) ((B.F x).step a ⊓ (B.F y).step b)

structure Gaussian (B : FieldData K) : Prop where
  mass : B.M.mass = 1
  invariant : ∀ g ι [Fintype ι] (S : B.M.Sub ι),
    rank (M := B.M) ((B.act.hom g).app ι S) = rank S
  equivariant : ∀ g (x : Path) a, Admissible x →
    (B.act.hom g).app Unit ((B.F x).step a) = (B.F (x.move g.1)).step a
  chain : ∀ I x y, On x I → On y I →
    (∀ s t, (x s ⊔ coordinatePartition I) ≤ (y t ⊔ coordinatePartition I) ∨ (y t ⊔ coordinatePartition I) ≤ (x s ⊔ coordinatePartition I)) →
    ∃ u v w, u^2 = covariance I x x ∧ u*v = covariance I x y ∧ v^2+w^2 = covariance I y y ∧
      ∀ a b, overlap B x y a b = gaussianTail u v w a b
  pair : ∀ x y, Admissible x → Admissible y → ∃ u v w, ∀ a b, overlap B x y a b = gaussianTail u v w a b
  scale : ∀ (c : ℝ≥0) x, c ≠ 0 → Admissible x → B.F (fun t => x (t / c)) = c • B.F x
  add : ∀ I J x y, On x I → On y J → Disjoint I J →
    B.F (fun t => if t ≤ 0 then x t ⊔ y t else x t ⊓ y t) = B.F x ⊞₂ B.F y
  lift : ∀ (r : ℝ≥0) I x, On x I →
    B.F (x.lift r I) = (r • B.F (PartitionPath.F (coordinatePartition I))) ⊞₂ B.F x
  distance : ∀ (r : ℝ≥0) I x y, On x I → On y I →
    dist (B.F (x.lift r I)) (B.F (y.lift r I)) = dist (B.F x) (B.F y)
  copies : ∀ {m} (c : BlockCopies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → Path) (a : κ → ℝ), (∀ i j, On (x i j) (c.I j)) →
    rank (M := B.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i)
      ((B.F (PartitionPath.listSum (List.ofFn fun j =>
        (PartitionPath.listSum (List.ofFn fun k => (x i j).move (c.g j k).1)).dilate (1 / √(c.q j))))).step (a i))) =
    rank (M := B.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i)
      ((B.F (PartitionPath.listSum (List.ofFn (x i)))).step (a i)))

theorem gaussian_verified (B : GaussianGeometry K) : Gaussian (dataOf B) where
  mass := B.mass
  invariant := B.rank_act
  equivariant g x a h := B.act_step_eq_step_move g x a ((eligible x).mp h)
  chain := by
    intro I x y hx hy h
    have pos (z : Path) : 0 ≤ covariance I z z :=
      intervalIntegral.integral_nonneg (partition_entropy_nonneg _ _) fun _ _ => mul_self_nonneg _
    have dx := (on_iff x I).mp hx
    have dy := (on_iff y I).mp hy
    obtain ⟨u,v,w,e,f,k⟩ := factor (b := covariance I x y) (pos x) (pos y) (PartitionPath.entropy_pairing_sq_le dx dy)
    exact ⟨u,v,w,e,f,k,B.chain I x y ⟨_,dx⟩ ⟨_,dy⟩ ⟨dx,dy,h⟩ u v w e f k⟩
  pair x y h k := B.normal x y ((eligible x).mp h) ((eligible y).mp k)
  scale c x hc hx := B.scale c x hc ((eligible x).mp hx)
  add I J x y h k := B.add I J x y ((on_iff _ _).mp h) ((on_iff _ _).mp k)
  lift r I x h := B.lift r I x ((on_iff _ _).mp h)
  distance r I x y h k := B.dist_lift r I x y ((on_iff _ _).mp h) ((on_iff _ _).mp k)
  copies := by
    intro m c ρ κ _ _ v x a h
    exact B.power c v x a fun i j => (on_iff _ _).mp (h i j)

#print axioms on_iff
#print axioms factor
#print axioms gaussian_verified
end AbsoluteShtuka.Laws
