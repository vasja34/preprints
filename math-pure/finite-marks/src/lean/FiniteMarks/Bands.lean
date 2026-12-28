module

public import FiniteMarks.Uniform

@[expose] public section
noncomputable section
namespace FiniteMarks

open Set

def shade (z : ℤ) := z % 2

def taper (s : ℝ) (z : ℤ) := max 0 (min 1 (3-3*|s-(z:ℝ)|))

theorem taper_core {s : ℝ} {z : ℤ} (h : |s-(z:ℝ)| < 2/3) :
    taper s z = 1 := by
  unfold taper
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem taper_other {s : ℝ} {z j : ℤ} (h : |s-(z:ℝ)| < 2/3)
    (same : shade j = shade z) (ne : j ≠ z) : taper s j = 0 := by
  have far : |(s:ℝ)-j| ≥ 1 := by
    by_contra! near
    rw [abs_lt] at near h
    have u : (j:ℝ) - z < 2 := by linarith
    have v : (z:ℝ) - j < 2 := by linarith
    have a : j - z < 2 := by exact_mod_cast u
    have b : z - j < 2 := by exact_mod_cast v
    unfold shade at same
    omega
  unfold taper
  exact max_eq_left (le_trans (min_le_right ..) (by linarith))

theorem cover_grid {K : Set Cube} (hc : IsCompact K) {g : Cube → ℝ}
    (hg : Continuous g) :
    ∃ s : Finset ℤ, ∀ x ∈ K, ∃ z ∈ s, |g x - (z:ℝ)| < 2/3 := by
  let U : ℤ → Set Cube := fun z => {x | |g x - (z:ℝ)| < 2/3}
  have op (z) : IsOpen (U z) :=
    isOpen_lt (hg.sub continuous_const).abs continuous_const
  have cover : K ⊆ ⋃ z, U z := by
    intro x _
    refine mem_iUnion.mpr ⟨⌊g x+1/2⌋,?_⟩
    change |g x - (↑⌊g x+1/2⌋:ℝ)| < 2/3
    rw [abs_lt]
    constructor <;> linarith [Int.floor_le (g x+1/2),Int.lt_floor_add_one (g x+1/2)]
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U op cover
  refine ⟨s,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨mem,xu⟩ := mem_iUnion.mp hi
  exact ⟨i,mem,xu⟩

def patch (g : Cube → ℝ) (s : Finset ℤ) (c : ℤ)
    (u : ℤ → ℕ → Cube → ℝ) (i : ℕ) (x : Cube) :=
  face i x + ∑ j ∈ s.filter (fun z => shade z = c),
    taper (g x) j * (u j i x - face i x)

theorem patch_valid {g : Cube → ℝ} (hg : Continuous g)
    (s : Finset ℤ) (c : ℤ) {u : ℤ → ℕ → Cube → ℝ}
    (hu : ∀ z, valid (u z)) : valid (patch g s c u) := by
  intro i
  constructor
  · apply (standard_faces i).1.add
    apply continuous_finsetSum
    intro z _
    have a := (hu z i).1
    have b := (standard_faces i).1
    unfold taper
    fun_prop
  intro x
  constructor
  · intro h
    have a (j : ℤ) := ((hu j i).2 x).1 h
    have b := ((standard_faces i).2 x).1 h
    simp [patch,a,b]
  intro h
  have a (j : ℤ) := ((hu j i).2 x).2 h
  have b := ((standard_faces i).2 x).2 h
  simp [patch,a,b]

theorem patch_core {g : Cube → ℝ} {s : Finset ℤ}
    (u : ℤ → ℕ → Cube → ℝ) {x : Cube} {z : ℤ} (mem : z ∈ s)
    (h : |g x - (z:ℝ)| < 2/3) (i : ℕ) :
    patch g s (shade z) u i x = u z i x := by
  unfold patch
  have hz : z ∈ s.filter (fun k => shade k = shade z) := Finset.mem_filter.mpr ⟨mem,rfl⟩
  rw [Finset.sum_eq_single_of_mem z hz]
  · rw [taper_core h]
    ring
  intro j hj ne
  rw [taper_other h (Finset.mem_filter.mp hj).2 ne, zero_mul]

theorem band_small {f d r : ℝ} {z : ℤ} (hd : 0 < d) (hr : d ≤ r)
    (h : |f/d - z| < 2/3) : |f-(z:ℝ)*d| < r := by
  rw [abs_lt] at h ⊢
  have l : (z:ℝ)-2/3 < f/d := by linarith
  have b : f/d < (z:ℝ)+2/3 := by linarith
  rw [lt_div_iff₀ hd] at l
  rw [div_lt_iff₀ hd] at b
  constructor <;> linarith

theorem preserve_global {K : Set Cube} (hc : IsCompact K) {m : ℕ}
    (hk : essential K m) {f : Cube → ℝ} (hf : Continuous f) :
    ∃ y : ℝ, ∃ n ≥ m, essential (fibre K f y) n := by
  classical
  by_contra! fail
  obtain ⟨n,mn,r,hr,small⟩ := uniform_block hc hf m (fun y => fail y m le_rfl)
  obtain ⟨l,nl,s,hs,other⟩ := uniform_block hc hf n (fun y => fail y n mn)
  let d := min r s
  have hd : 0 < d := lt_min hr hs
  let g := fun x => f x / d
  have hg : Continuous g := hf.div_const d
  obtain ⟨nodes,cover⟩ := cover_grid hc hg
  choose u uv miss using small
  choose v vv avoid using other
  let A := fun j : ℤ => u (j*d)
  let B := fun j : ℤ => v (j*d)
  let w := fun i => if i < n then patch g nodes 0 A i else patch g nodes 1 B i
  have ok : valid w := by
    intro i
    unfold w
    split
    · exact patch_valid hg nodes 0 (u:=A) (fun j => uv (j*d)) i
    · exact patch_valid hg nodes 1 (u:=B) (fun j => vv (j*d)) i
  obtain ⟨x,mem,zero⟩ := hk l (mn.trans nl) w ok
  obtain ⟨z,zs,hz⟩ := cover x mem
  have parity : shade z = 0 ∨ shade z = 1 := by unfold shade; omega
  rcases parity with even|odd
  · apply miss (z*d) x mem (band_small hd (min_le_left _ _) hz)
    intro i a b
    have p := zero i a (lt_of_lt_of_le b nl)
    have q := patch_core A zs hz i
    rw [even] at q
    simp only [w,ite_eq_left b] at p
    exact q.symm.trans p
  apply avoid (z*d) x mem (band_small hd (min_le_right _ _) hz)
  intro i a b
  have p := zero i (mn.trans a) b
  have q := patch_core B zs hz i
  rw [odd] at q
  simp only [w,ite_eq_right (not_lt.mpr a)] at p
  exact q.symm.trans p

theorem keep_tail {K : Set Cube} (hc : IsCompact K) {m : ℕ}
    (hk : essential K m) {f : Cube → ℝ} (hf : ContinuousOn f K) :
    ∃ y : ℝ, ∃ n ≥ m, IsCompact (fibre K f y) ∧ essential (fibre K f y) n := by
  let onK : C(↥K,ℝ) := ⟨K.domRestrict f,hf.domRestrict⟩
  obtain ⟨g,agrees⟩ := ContinuousMap.exists_restrict_eq hc.isClosed onK
  obtain ⟨y,n,hn,ok⟩ := preserve_global hc hk g.continuous
  have eq : fibre K f y = fibre K g y := by
    ext x
    change (x ∈ K ∧ f x = y) ↔ (x ∈ K ∧ g x = y)
    by_cases a : x ∈ K
    · have b : g x = f x := DFunLike.congr_fun agrees (⟨x,a⟩:↥K)
      rw [b]
    simp [a]
  refine ⟨y,n,hn,?_⟩
  rw [eq]
  exact ⟨hc.inter_right (isClosed_eq g.continuous continuous_const),ok⟩
end FiniteMarks
