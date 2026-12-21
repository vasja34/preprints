import SymplecticTomography.Geometry
import SymplecticTomography.Adversary

/-! The global block chart and its dimension. -/

noncomputable section
open Set Filter Topology Module Matrix
open scoped Matrix.Norms.Operator

namespace SymplecticTomography

variable {ι : Type} [Fintype ι]

def budget (ι : Type) [Fintype ι] := Fintype.card ι * (Fintype.card ι + 1)

theorem linear_analytic {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (ha : ∀ x y, f (x + y) = f x + f y) (hm : ∀ (c : ℝ) x, f (c • x) = c • f x)
    (x : E) : AnalyticAt ℝ f x :=
  let L : E →ₗ[ℝ] F := { toFun := f, map_add' := ha, map_smul' := hm }
  L.toContinuousLinearMap.analyticAt x

theorem analytic_pair (x y : Vec ι) (A : Sq ι) :
    AnalyticAt ℝ (fun B => pair B x y) A := by
  apply linear_analytic
  · intros; simp only [pair, Matrix.add_mulVec, dotProduct_add]
  · intros; simp only [pair, Matrix.smul_mulVec, dotProduct_smul]

theorem analytic_energy (v : Vec ι) (A : Sq ι) : AnalyticAt ℝ (energy v) A :=
  analytic_pair v v A

theorem near_positive {A : Sq ι} (hA : A.PosDef) :
    ∀ᶠ B in 𝓝 A, Bᵀ = B → B.PosDef := by
  have hK := isCompact_sphere (0 : Vec ι) 1
  have h : ∀ᶠ B in 𝓝 A, ∀ x ∈ Metric.sphere (0 : Vec ι) 1, 0 < pair B x x := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hn : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hc : Continuous (fun z : Sq ι × Vec ι => pair z.1 z.2 z.2) := by
      unfold pair
      fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (pair_pos hA hn))
  filter_upwards [h] with B hb hsym
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym)
  intro x hx
  have ht := hb (‖x‖⁻¹ • x) (by
    rw [Metric.mem_sphere, dist_zero_right]
    simpa using norm_smul_inv_norm (𝕜 := ℝ) hx)
  rw [pair_smul_l, pair_smul_r] at ht
  have hp : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hq := pos_of_mul_pos_right (pos_of_mul_pos_right ht hp.le) hp.le
  simpa [pair] using hq

section Inverse
variable [DecidableEq ι]

theorem analytic_inverse {A : Sq ι} (hA : A.PosDef) :
    AnalyticAt ℝ (fun X : Sq ι => X⁻¹) A := by
  simp only [nonsing_inv_eq_ringInverse]
  exact analyticAt_inverse (𝕜 := ℝ) hA.isUnit.unit

omit [DecidableEq ι] in
theorem analytic_leading (G : Form ι) :
    AnalyticAt ℝ (fun M : Form ι => M.toBlocks₁₁) G := by
  apply linear_analytic <;> intros <;> rfl

theorem analytic_shear {G : Form ι} (hG : G ∈ model ι) : AnalyticAt ℝ shear G := by
  have ha := (analytic_inverse (leading_pos hG)).comp (f := fun M : Form ι => M.toBlocks₁₁) (analytic_leading G)
  exact ha.fun_mul (linear_analytic (fun M : Form ι => M.toBlocks₁₂)
    (fun _ _ => rfl) (fun _ _ => rfl) G)

end Inverse

variable [LinearOrder ι]

abbrev Up (ι : Type) [LinearOrder ι] := {p : ι × ι // p.1 ≤ p.2}

def ordered (i j : ι) : Up ι := ⟨(min i j, max i j), min_le_max⟩

theorem up_card : 2 * Fintype.card (Up ι) = budget ι := by
  let m : Up ι → Sym2 ι := fun a => s(a.val.1, a.val.2)
  have hin : Function.Injective m := by
    rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨k,l⟩,hkl⟩ h
    change s(i,j) = s(k,l) at h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have ht : i = j := le_antisymm hij hkl
      subst j
      rfl
  have hsur : Function.Surjective m := by
    intro a
    induction a using Sym2.ind with
    | mk i j =>
      rcases le_total i j with h | h
      · exact ⟨⟨(i,j), h⟩, rfl⟩
      · exact ⟨⟨(j,i), h⟩, Sym2.eq_swap⟩
  rw [Fintype.card_congr (Equiv.ofBijective m ⟨hin, hsur⟩), Sym2.card,
    Nat.two_mul_choose_two, Nat.add_sub_cancel, mul_comm, budget]

abbrev Triangle (ι : Type) [LinearOrder ι] := Up ι → ℝ
abbrev Parameters (ι : Type) [LinearOrder ι] := Triangle ι × Triangle ι

def pack (A : Sq ι) : Triangle ι := fun a => A a.val.1 a.val.2
def fill (a : Triangle ι) : Sq ι := Matrix.of fun i j => a (ordered i j)

omit [Fintype ι] in
theorem fill_symm (a : Triangle ι) : (fill a)ᵀ = fill a := by
  ext i j
  simp [fill, ordered, min_comm, max_comm]

omit [Fintype ι] in
theorem pack_fill (a : Triangle ι) : pack (fill a) = a := by
  funext ⟨⟨i, j⟩, h⟩
  change i ≤ j at h
  simp [pack, fill, ordered, min_eq_left h, max_eq_right h]

omit [Fintype ι] in
theorem fill_pack {A : Sq ι} (ha : Aᵀ = A) : fill (pack A) = A := by
  ext i j
  rcases le_total i j with h | h
  · simp [pack, fill, ordered, min_eq_left h, max_eq_right h]
  · simp only [pack, fill, of_apply, ordered, min_eq_right h, max_eq_left h]
    exact congrArg (fun M : Sq ι => M i j) ha

def parameterize (t : Parameters ι) := assemble (fill t.1) (fill t.2)
def coordinates (G : Form ι) := (pack G.toBlocks₁₁, pack (shear G))

theorem parameterize_coordinates {G : Form ι} (h : G ∈ model ι) :
    parameterize (coordinates G) = G := by
  simp only [parameterize, coordinates, fill_pack (symmetric (leading_pos h)),
    fill_pack (decompose h).1, (decompose h).2]

theorem coordinates_parameterize {t : Parameters ι} (h : (fill t.1).PosDef) :
    coordinates (parameterize t) = t := by
  change (pack (fill t.1), pack (shear (assemble (fill t.1) (fill t.2)))) = t
  rw [shear_assemble h, pack_fill, pack_fill]

theorem analytic_coordinates {G : Form ι} (h : G ∈ model ι) :
    AnalyticAt ℝ coordinates G := by
  have hp := linear_analytic (pack (ι := ι)) (fun _ _ => rfl) (fun _ _ => rfl)
  exact ((hp _).comp (analytic_leading G)).prod ((hp _).comp (analytic_shear h))

theorem analytic_parameterize {t : Parameters ι} (h : (fill t.1).PosDef) :
    AnalyticAt ℝ parameterize t := by
  have ha := linear_analytic (fun u : Parameters ι => fill u.1) (fun _ _ => rfl) (fun _ _ => rfl) t
  have hs := linear_analytic (fun u : Parameters ι => fill u.2) (fun _ _ => rfl) (fun _ _ => rfl) t
  have hi := (analytic_inverse h).comp (f := fun u : Parameters ι => fill u.1) ha
  let join : Sq ι × Sq ι × Sq ι × Sq ι → Form ι :=
    fun a => fromBlocks a.1 a.2.1 a.2.2.1 a.2.2.2
  have hj := linear_analytic join (fun _ _ => (fromBlocks_add ..).symm) (fun _ _ => (fromBlocks_smul ..).symm)
  exact (hj _).comp (ha.prod ((ha.fun_mul hs).prod ((hs.fun_mul ha).prod
    (hi.fun_add ((hs.fun_mul ha).fun_mul hs)))))

theorem model_chart {G : Form ι} (h : G ∈ model ι) :
    Regular.Chart (model ι) G parameterize coordinates := by
  have hd : (fill (coordinates G).1).PosDef := by
    unfold coordinates
    rw [fill_pack (symmetric (leading_pos h))]
    exact leading_pos h
  refine ⟨analytic_parameterize hd, analytic_coordinates h, ?_, ?_⟩
  · have ha := linear_analytic (fun u : Parameters ι => fill u.1)
      (fun _ _ => rfl) (fun _ _ => rfl) (coordinates G)
    filter_upwards [ha.continuousAt.eventually (near_positive hd)] with t ht
    have hp := ht (fill_symm _)
    exact ⟨assemble_model hp (fill_symm _), coordinates_parameterize hp⟩
  · exact Eventually.of_forall fun _ hg => parameterize_coordinates hg

theorem model_rich : Regular.Rich (budget ι) (model ι) := by
  refine ⟨⟨1, model_one⟩, fun G hG => .mk ?_ (model_chart hG)⟩
  rw [finrank_prod, finrank_pi, ← two_mul, up_card]

end SymplecticTomography

