import SplitArithmetic.Padding

/-! Length-one generators and an integral basis of their relations.
The slot count includes torsion relations. -/
namespace SplitArithmetic.Build
open Module
variable {ι G A : Type} [AddCommGroup G] [AddCommGroup A] [Fintype ι]

theorem unpack [DecidableEq ι] (f : Col ι →ₗ[ℤ] G) :
    weights (fun i => f (piece i)) = f :=
  linear_columns (fun _ => weights_single _ _)

theorem by_labels [DecidableEq ι] (f : Col ι →ₗ[ℤ] G) (M : Submodule ℤ G)
    (e : ∀ i, f (piece i) ∈ M) (v : Col ι) : f v ∈ M := by
  rw [← unpack f]
  exact M.sum_mem fun i _ => M.smul_mem _ (e i)

omit [Fintype ι] in
theorem through {f : Col ι →ₗ[ℤ] G} {κ : Type} [Fintype κ] [DecidableEq κ]
    (g : Col κ →ₗ[ℤ] Col ι) (v : g.range = f.ker) (a : Function.Surjective f)
    (q : Col ι →ₗ[ℤ] A) (e : ∀ i, q (g (piece i)) = 0) :
    ∃ y : G →ₗ[ℤ] A, ∀ x, y (f x) = q x := by
  have k : q ∘ₗ g = 0 := linear_columns e
  apply descend a
  rw [← v]
  rintro _ ⟨x,rfl⟩
  exact LinearMap.congr_fun k x

theorem relations_list {κ : Type} [Fintype κ]
    {q : Col ι →ₗ[ℤ] G} (a : Function.Surjective q)
    (v : Fintype.card ι = finrank ℤ G + Fintype.card κ) :
    ∃ g : Col κ →ₗ[ℤ] Col ι, g.range = q.ker := by
  have r := rank_count a
  have h : finrank ℤ q.ker = Fintype.card κ := by omega
  let b := (finBasisOfFinrankEq ℤ q.ker h).reindex (Fintype.equivFin κ).symm
  let f := b.equivFun.symm
  refine ⟨q.ker.subtype ∘ₗ f.toLinearMap,?_⟩
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact (f z).property
  intro j
  obtain ⟨y,t⟩ := f.surjective ⟨x,j⟩
  exact ⟨y,show (f y).val = x by rw [t]⟩

abbrev Letters (ρ κ : Type) := ρ ⊕ κ
abbrev Reserve (n h : ℕ) := Option (Fin n ⊕ Fin h)

theorem labels {h : ℕ} {χ : G →ₗ[ℤ] ZMod h} (c : Function.Surjective χ)
    [Module.Finite ℤ G] (ρ : Type) [Fintype ρ] [DecidableEq ρ] :
    ∃ n : ℕ, ∃ q : Col (Letters ρ (Reserve n h)) →ₗ[ℤ] G,
      Function.Surjective q ∧ χ ∘ₗ q = lengthMap _ h := by
  obtain ⟨n,f,u⟩ := Module.Finite.exists_fin' ℤ G
  obtain ⟨a,v⟩ := c 1
  choose z hz using fun i => ZMod.intCast_surjective (χ (f (piece i)))
  let x : Letters ρ (Reserve n h) → G
    | .inr (.some (.inl i)) => f (piece i)+(1-z i) • a
    | _ => a
  let q := weights x
  refine ⟨n,q,?_,?_⟩
  · rintro y
    obtain ⟨t,rfl⟩ := u y
    apply by_labels f q.range _ t
    intro i
    have e : a ∈ q.range := ⟨piece (.inr none),weights_single x _⟩
    have g : f (piece i)+(1-z i) • a ∈ q.range :=
      ⟨piece (.inr (.some (.inl i))),weights_single x _⟩
    simpa using q.range.sub_mem g (q.range.smul_mem (1-z i) e)
  apply linear_columns
  intro i
  rw [LinearMap.comp_apply, lengthMap, weights_single]
  rw [weights_single]
  rcases i with i|(_|⟨i|j⟩)
  · exact v
  · exact v
  · simp [x,v,zsmul_eq_mul,hz]
  exact v

end SplitArithmetic.Build
