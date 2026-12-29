module

public import CommonBounds.EndpointSearch

/-! # Exact audit of the rounded inverse example -/

@[expose] public section
noncomputable section
namespace CommonBounds

def reportDown (n : ℝ) (B : Sheet) : Sheet := fun x y => (⌊n*B x y⌋:ℝ)/n

theorem down_error {q : ℝ → ℝ} {n : ℝ} (h : Tent q) (p : 0 < n) :
    Compatible (reportDown n (commonBound q)) (1/n) q := by
  refine ⟨h,?_,?_⟩
  · intro x y _ _
    rw [addOffset,reportDown,← add_div,le_div_iff₀ p,mul_comm]
    exact (Int.lt_floor_add_one _).le
  intro x y _ _
  rw [addOffset,reportDown,div_le_iff₀ p]
  linarith only [Int.floor_le (n*commonBound q x y),div_mul_cancel₀ (1:ℝ) p.ne',(zero_le_one : (0:ℝ) ≤ 1)]

theorem down_numerator {x y n : ℝ} {j : ℤ} (p : 0 < x) (b : x ≤ 1/4)
    (r : x ≤ y) (u : y ≤ 1) (l : 0 < n) (k : 0 ≤ j)
    (s : (j:ℝ) ≤ n*x)
    (v : ((j:ℝ)+n*y*x/3)^2 ≤ (n*(y+x/3))^2*x)
    (w : n*x < (j:ℝ)+1 ∨ (n*(y+x/3))^2*x < ((j:ℝ)+1+n*y*x/3)^2) :
    reportDown n (commonBound quadraticGap) x y = (j:ℝ)/n := by
  have a : UnitPt x := ⟨p.le,r.trans u⟩
  have e : UnitPt y := ⟨p.le.trans r,u⟩
  have z : 0 ≤ (j:ℝ) := by exact_mod_cast k
  have d : 0 < n*(y+x/3) := by have := e.1; positivity
  have h : 0 ≤ n*y*x/3 := by have := e.1; positivity
  have f : ⌊n*commonBound quadraticGap x y⌋ = j := by
    rw [common_global a e,global_root p.le b r u,Int.floor_eq_iff,mul_min_of_nonneg _ _ l.le,
      le_min_iff,min_lt_iff]
    have eq : (n*(y+x/3)*√x)^2 = (n*(y+x/3))^2*x := by rw [mul_pow,Real.sq_sqrt p.le]
    have o := mul_nonneg d.le (Real.sqrt_nonneg x)
    refine ⟨⟨s,?_⟩,?_⟩
    · have g : (j:ℝ)+n*y*x/3 ≤ n*(y+x/3)*√x := by
        by_contra! i
        linarith only [eq,v,mul_pos (sub_pos.mpr i) (show
          0 < (j:ℝ)+n*y*x/3+n*(y+x/3)*√x by linarith)]
      linarith only [g]
    rcases w with w|w
    · exact Or.inl w
    right
    by_contra! i
    have g : (j:ℝ)+1+n*y*x/3 ≤ n*(y+x/3)*√x := by linarith only [i]
    linarith only [eq,w,mul_nonneg (sub_nonneg.mpr g) (show
      0 ≤ n*(y+x/3)*√x+((j:ℝ)+1+n*y*x/3) by linarith)]
  rw [reportDown,f]

def quarterData := reportDown 4092 (commonBound quadraticGap)
def quarterSearch := endpoints quarterData (1/4092) (1/4)

theorem quarter_first :
    quarterData (1/8) (1/4) = 379/4092 ∧ quarterData (1/4) (3/8) = 809/4092 := by
  constructor
  · have h : quarterData (1/8) (1/4) = ((379:ℤ):ℝ)/4092 := by
      apply down_numerator <;> norm_num
    simpa using h
  have h : quarterData (1/4) (3/8) = ((809:ℤ):ℝ)/4092 := by
    apply down_numerator <;> norm_num
  simpa using h

theorem quarter_next {a b t x y : ℝ} {n : ℕ} {L R : ℤ}
    (f : quarterSearch n = (a,b)) (e : (a+b)/2 = t)
    (p : quarterData (1/4-t) (1/4) = (L:ℝ)/4092)
    (q : quarterData (1/4) (1/4+t) = (R:ℝ)/4092)
    (d : (if 1/4-t-(L:ℝ)/4092 ≤ 1/4092 ∨ 1/4-(R:ℝ)/4092 ≤ 1/4092
          then (a,t) else (t,b)) = (x,y)) : quarterSearch (n+1) = (x,y) := by
  unfold quarterSearch at f ⊢
  rw [endpoints,f]
  dsimp only
  rw [e,p,q]
  exact d

theorem quarter_ten :
    quarterSearch 1 = (1/8,1/4) ∧ quarterSearch 9 = (383/2048,3/16) ∧
      quarterSearch 10 = (383/2048,767/4096) := by
  have h0 : quarterSearch 0 = (0,1/4) := by norm_num [quarterSearch,endpoints,min_def]
  have h1 : quarterSearch 1 = (1/8,1/4) := by
    refine quarter_next h0 (t:=1/8) (L:=379) (R:=809) (by norm_num) ?_ ?_ (by norm_num)
    · apply down_numerator <;> norm_num
    · apply down_numerator <;> norm_num
  have h2 : quarterSearch 2 = (1/8,3/16) := by
    refine quarter_next h1 (t:=3/16) (L:=255) (R:=916) (by norm_num) ?_ ?_ (by norm_num)
    · apply down_numerator <;> norm_num
    · apply down_numerator <;> norm_num
  have h3 : quarterSearch 3 = (5/32,3/16) := by
    refine quarter_next h2 (t:=5/32) (L:=320) (R:=863) (by norm_num) ?_ ?_ (by norm_num)
    · apply down_numerator <;> norm_num
    · apply down_numerator <;> norm_num
  have h4 : quarterSearch 4 = (11/64,3/16) := by
    refine quarter_next h3 (t:=11/64) (L:=289) (R:=889) (by norm_num) ?_ ?_ (by norm_num)
    · apply down_numerator <;> norm_num
    · apply down_numerator <;> norm_num
  have h5 : quarterSearch 5 = (23/128,3/16) := by
    refine quarter_next h4 (t:=23/128) (L:=272) (R:=903) (by norm_num) ?_ ?_ (by norm_num)
    · apply down_numerator <;> norm_num
    · apply down_numerator <;> norm_num
  have h6 : quarterSearch 6 = (47/256,3/16) := by
    refine quarter_next h5 (t:=47/256) (L:=264) (R:=909) (by norm_num) ?_ ?_ (by norm_num)
    · apply down_numerator <;> norm_num
    · apply down_numerator <;> norm_num
  have h7 : quarterSearch 7 = (95/512,3/16) := by
    refine quarter_next h6 (t:=95/512) (L:=260) (R:=913) (by norm_num) ?_ ?_ (by norm_num)
    · apply down_numerator <;> norm_num
    · apply down_numerator <;> norm_num
  have h8 : quarterSearch 8 = (191/1024,3/16) := by
    refine quarter_next h7 (t:=191/1024) (L:=257) (R:=914) (by norm_num) ?_ ?_ (by norm_num)
    · apply down_numerator <;> norm_num
    · apply down_numerator <;> norm_num
  have h9 : quarterSearch 9 = (383/2048,3/16) := by
    refine quarter_next h8 (t:=383/2048) (L:=256) (R:=915) (by norm_num) ?_ ?_ (by norm_num)
    · apply down_numerator <;> norm_num
    · apply down_numerator <;> norm_num
  have h10 : quarterSearch 10 = (383/2048,767/4096) := by
    refine quarter_next h9 (t:=767/4096) (L:=256) (R:=916) (by norm_num) ?_ ?_ (by norm_num)
    · apply down_numerator <;> norm_num
    · apply down_numerator <;> norm_num
  exact ⟨h1,h9,h10⟩

theorem short_length :
    Compatible quarterData (1/4092) quadraticGap ∧
    quadraticGap (1/4) - (quarterSearch 10).2 = 1/4096 ∧
    upperRadius (2*(1/4092)) = 1/62 ∧
    1/4-(quarterSearch 10).2-upperRadius (2*(1/4092)) ≤ inputDiagonal quadraticGap (1/4) ∧
    inputDiagonal quadraticGap (1/4) ≤ 1/4-(quarterSearch 10).1 := by
  have e : upperRadius (2*(1/4092)) = 1/62 := by
    unfold upperRadius
    rw [← eq_sub_iff_add_eq',Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  refine ⟨down_error quadratic_tent (by norm_num),?_,e,?_⟩
  · rw [quarter_ten.2.2]
    norm_num [quadraticGap]
  rw [quarter_ten.2.2,e]
  norm_num [inputDiagonal,quadraticGap]

end CommonBounds
