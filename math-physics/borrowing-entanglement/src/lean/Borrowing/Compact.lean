module

public import Borrowing.Sorting
public import Borrowing.Uniform

@[expose] public section

/-! Extrema are genuine finite-dimensional optima. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ}

instance : TopologicalSpace (Catalyst n) := by unfold Catalyst; infer_instance
instance : TopologicalSpace (Spectrum m) := by unfold Spectrum; infer_instance

instance : CompactSpace (Catalyst n) := by
  let K := {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, (w i)^2 = 1}
  have eq : K = Set.Icc 0 1 ∩ {w : Fin n → ℝ | ∑ i, (w i)^2 = 1} := by
    ext w
    exact ⟨fun h => ⟨⟨h.1,(show Catalyst n from ⟨w,h⟩).le_one⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have hc : IsCompact K := by
    rw [eq]
    exact isCompact_Icc.inter_right (isClosed_eq
      (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const)
  exact isCompact_iff_compactSpace.mp hc

instance : CompactSpace (Spectrum m) := by
  let K := {p : Fin m → ℝ | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}
  have eq : K = Set.Icc 0 1 ∩ {p : Fin m → ℝ | ∑ j, p j = 1} := by
    ext p
    exact ⟨fun h => ⟨⟨h.1,(show Spectrum m from ⟨p,h⟩).le_one⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have hc : IsCompact K := by
    rw [eq]
    exact isCompact_Icc.inter_right (isClosed_eq
      (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
  exact isCompact_iff_compactSpace.mp hc

variable {X : Type*} [TopologicalSpace X]

theorem continuous_branch {w : X → Catalyst n} {p : X → Spectrum m}
    (hw : Continuous w) (hp : Continuous p) (i : Fin (n*m)) :
    Continuous (fun x => branch (w x) (p x) i) := by
  refine continuous_sorted (a:=fun x => product (w x) (p x)) ?_
    (fun x => product_nonneg (w x) (p x)) i
  have h1 : Continuous (fun v : Catalyst n => (v : Fin n → ℝ)) := continuous_subtypeVal
  have h2 : Continuous (fun v : Spectrum m => (v : Fin m → ℝ)) := continuous_subtypeVal
  exact continuous_pi fun k => ((continuous_apply (finProdFinEquiv.symm k).1).comp
    (h1.comp hw)).mul (((continuous_apply (finProdFinEquiv.symm k).2).comp (h2.comp hp)).sqrt)

theorem continuous_cost {w : X → Catalyst n} {r p : X → Spectrum m}
    (hw : Continuous w) (hr : Continuous r) (hp : Continuous p) :
    Continuous (fun x => cost (w x) (r x) (p x)) :=
  (continuous_finsetSum _ fun i _ =>
    ((continuous_branch hw hr i).sub (continuous_branch hw hp i)).pow 2).sqrt

theorem minimum_attained [CompactSpace X] [Nonempty X] {f : X → ℝ} (hf : Continuous f) :
    ∃ x, f x = ⨅ y, f y := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  have h : IsLeast (Set.range f) (f x) := ⟨⟨x,rfl⟩,by
    rintro _ ⟨y,rfl⟩
    exact hx (Set.mem_univ y)⟩
  exact ⟨x,h.csInf_eq.symm⟩

theorem maximum_attained [CompactSpace X] [Nonempty X] {f : X → ℝ} (hf : Continuous f) :
    ∃ x, f x = ⨆ y, f y := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  have h : IsGreatest (Set.range f) (f x) := ⟨⟨x,rfl⟩,by
    rintro _ ⟨y,rfl⟩
    exact hx (Set.mem_univ y)⟩
  exact ⟨x,h.csSup_eq.symm⟩

theorem continuous_maximum {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {f : X → Y → ℝ}
    (h : Continuous (Function.uncurry f)) : Continuous (fun x => ⨆ y, f x y) := by
  simpa only [Set.image_univ,iSup] using isCompact_univ.continuous_sSup (f:=f) h

theorem best_attained [NeZero n] (r p : Spectrum m) :
    ∃ w : Catalyst n, cost w r p = best n r p :=
  minimum_attained (f:=fun w : Catalyst n => cost w r p)
    (continuous_cost continuous_id continuous_const continuous_const)

end Borrowing
