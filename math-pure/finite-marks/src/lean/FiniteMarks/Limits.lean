module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace FiniteMarks

open Set Filter Topology

def capped (m : ℕ) (d : ℝ) := min 1 ((m : ℝ) * d)

theorem net_bound (d : ℕ → ℝ) (pos : ∀ m, 0 ≤ d m)
    (near : ∀ m : ℕ, 0 < m → d m ≤ 1 / (m : ℝ)^2) :
    Tendsto (fun m => capped m (d m)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
  · exact Eventually.of_forall (fun i => le_min zero_le_one (mul_nonneg (by positivity) (pos i)))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have hh : (0:ℝ) < m := by exact_mod_cast hm
  refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left (near m hm) hh.le).trans ?_)
  field_simp
  exact le_rfl

theorem away (d : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (far : ∀ m, c ≤ d m) :
    Tendsto (fun m => capped m (d m)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (1/c))] with m hm
  exact (min_eq_left (((div_le_iff₀ hc).mp hm).trans
    (mul_le_mul_of_nonneg_left (far m) (by positivity)))).symm

theorem clipped_stability {m : ℕ} {d e t : ℝ} (h : |d-e| ≤ t) :
    |capped m d - capped m e| ≤ (m : ℝ) * t := by
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp h).1 (Nat.cast_nonneg (α:=ℝ) m)
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp h).2 (Nat.cast_nonneg (α:=ℝ) m)
  have z := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ((abs_nonneg _).trans h)
  unfold capped
  rw [abs_le]
  constructor <;> cases le_total 1 ((m:ℝ)*d) <;> cases le_total 1 ((m:ℝ)*e) <;>
    simp only [min_eq_left, min_eq_right, *] <;> linarith

open scoped Classical in
theorem two_limits {X : Type*} (K : ℕ → Set X) (mono : Monotone K)
    (x : X) (d : ℕ → ℕ → ℝ) (pos : ∀ i m, 0 ≤ d i m)
    (inside : ∀ i, x ∈ K i → ∀ m : ℕ, 0 < m → d i m ≤ 1 / (m : ℝ)^2)
    (outside : ∀ i, x ∉ K i → ∃ c : ℝ, 0 < c ∧ ∀ m, c ≤ d i m) :
    ∃ g : ℕ → ℝ, (∀ i, Tendsto (fun m => capped m (d i m)) atTop (𝓝 (g i))) ∧
      Tendsto g atTop (𝓝 (if x ∈ ⋃ i, K i then 0 else 1)) := by
  refine ⟨fun i => if x ∈ K i then 0 else 1, ?_, ?_⟩
  · intro i
    by_cases hx : x ∈ K i
    · simp only [hx, ↓reduceIte]
      exact net_bound _ (pos i) (inside i hx)
    simp only [hx, ↓reduceIte]
    obtain ⟨_,h,f⟩ := outside i hx
    exact away _ h f
  refine tendsto_const_nhds.congr' ?_
  split_ifs with hx
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    filter_upwards [eventually_ge_atTop i] with j hj
    exact (ite_eq_left (mono hj hi)).symm
  exact Eventually.of_forall (fun i => (ite_eq_right (fun h => hx (mem_iUnion.mpr ⟨i,h⟩))).symm)

-- The Baire space is the dense G-delta of bad inputs. A small open event
-- containing points of the dense finite class meets its image again.
theorem small_often {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [BaireSpace Y]
    {A : Set X} (ha : Dense A) (j : Y → X) (hj : Topology.IsInducing j) (hd : DenseRange j)
    (q : ℕ → X → ℝ) (hc : ∀ n, Continuous (q n))
    (good : ∀ x ∈ A, Tendsto (fun n => q n x) atTop (𝓝 0)) :
    Dense {y : Y | ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, q n (j y) < ε} := by
  let G (r : ℕ × ℕ) := ⋃ n : ℕ, ⋃ (_ : r.2 ≤ n), {x | q n x < 1 / ((r.1:ℝ)+1)}
  have ho (r) : IsOpen (G r) := isOpen_iUnion (fun n => isOpen_iUnion
    (fun _ => isOpen_lt (hc n) continuous_const))
  have hdG (r) : Dense (G r) := by
    apply ha.mono
    intro x hx
    obtain ⟨n,hn⟩ := eventually_atTop.1 ((good x hx).eventually
      (gt_mem_nhds (show (0:ℝ) < 1 / ((r.1:ℝ)+1) by positivity)))
    exact mem_iUnion.mpr ⟨max n r.2,mem_iUnion.mpr ⟨le_max_right _ _,hn _ (le_max_left _ _)⟩⟩
  have down (r) : Dense (j ⁻¹' G r) := by
    rw [dense_iff_inter_open]
    intro U hU ne
    obtain ⟨V,hV,rfl⟩ := hj.isOpen_iff.mp hU
    obtain ⟨y,hy⟩ := ne
    obtain ⟨z,hz⟩ := hd.exists_mem_open (hV.inter (ho r))
      ((hdG r).inter_open_nonempty V hV ⟨j y,hy⟩)
    exact ⟨z,hz⟩
  apply (dense_iInter_of_isOpen (fun r => (ho r).preimage hj.continuous) down).mono
  intro y hy ε he N
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show j y ∈ G (k,N) from mem_iInter.mp hy (k,N))
  obtain ⟨hn',ht⟩ := mem_iUnion.mp hn
  exact ⟨n,hn',lt_trans ht hk⟩

end FiniteMarks
