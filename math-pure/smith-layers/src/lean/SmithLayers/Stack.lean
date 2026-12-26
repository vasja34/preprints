module

public import SmithLayers.Ambient

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E]
  [Fintype F] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [DecidableEq E] [DecidableEq F] [DecidableEq C] {J : Matrix E A ℤ}
  {π : Matrix C E ℤ} {K : Matrix E B ℤ} {q : D → ℤ}

def stack (M : Matrix C B ℤ) (c : ℤ) := Matrix.fromRows M (c • (1 : Matrix B B ℤ))
def capped (c : ℤ) (q : D → ℤ) (i : D) := (Int.gcd (q i) c : ℤ)

/- Compensation in the bottom block uses the inverse column change. -/
omit [DecidableEq C] [DecidableEq F] in
theorem stack_change {M : Matrix C B ℤ} {N : Matrix F D ℤ}
    (a : Reform M N) (c : ℤ) : Reform (stack M c) (stack N c) := by
  obtain ⟨V,W,X,Y,v,w,e,f⟩ := a
  refine ⟨V,W,Matrix.fromBlocks X 0 0 W, Matrix.fromBlocks Y 0 0 V,v,w,?_,?_⟩
  · simp only [Matrix.zero_mul,Matrix.one_mul,smul_zero,add_zero,zero_add,
      stack,Matrix.fromRows_mul, Matrix.fromBlocks_mul_fromRows, Matrix.smul_mul,
      Matrix.mul_smul,w,e]
  simp only [Matrix.zero_mul,Matrix.mul_one,Matrix.one_mul,smul_zero,add_zero,zero_add,
      stack,Matrix.fromRows_mul,Matrix.fromBlocks_mul_fromRows,Matrix.smul_mul,Matrix.mul_smul,f]

theorem gcd_kills (a c : ℤ) {G : Type} [AddCommGroup G] (x : G) :
    a • x = 0 ∧ c • x = 0 ↔ (Int.gcd a c : ℤ) • x = 0 := by
  constructor
  · rintro ⟨h,g⟩
    rw [Int.gcd_eq_gcd_ab,add_smul,mul_comm a,mul_comm c,mul_smul,mul_smul,h,g,smul_zero,
      smul_zero,add_zero]
  intro t
  have e (b : ℤ) (h : (Int.gcd a c : ℤ) ∣ b) : b • x = 0 := by
    obtain ⟨d,rfl⟩ := h
    rw [mul_comm,mul_smul,t,smul_zero]
  exact ⟨e _ (Int.gcd_dvd_left _ _),e _ (Int.gcd_dvd_right _ _)⟩

theorem stack_diag (c : ℤ) (q : D → ℤ) :
    Reform (stack (Matrix.diagonal q) c) (Matrix.diagonal (capped c q)) := by
  apply Reform.test
  intro G _ x
  have e : act (stack (Matrix.diagonal q) c) x =
      Sum.elim (act (Matrix.diagonal q) x) (fun i => c • x i) := by
    funext i
    cases i
    · rfl
    simp only [stack,act,Matrix.fromRows_apply_inr,Matrix.smul_apply,Matrix.one_apply]
    simp [mul_ite]
  rw [e,diagonal,diagonal]
  simp only [funext_iff,Sum.forall,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,← forall_and,
    capped,gcd_kills]

omit [DecidableEq D] [Fintype D] in
theorem cap_order (c : ℤ) (h : OrderedFactors q) : OrderedFactors (capped c q) := by
  refine ⟨fun _ => Int.natCast_nonneg _,fun i j => ?_⟩
  have e {x y : ℤ} (t : x ∣ y) : (Int.gcd x c : ℤ) ∣ (Int.gcd y c : ℤ) :=
    Int.dvd_coe_gcd ((Int.gcd_dvd_left _ _).trans t) (Int.gcd_dvd_right _ _)
  exact (h.2 i j).imp e e

omit [DecidableEq C] in
theorem stack_smith {M : Matrix C B ℤ} (h : Smith M q) (c : ℤ) :
    Smith (stack M c) (capped c q) :=
  ⟨((stack_change h.1.reform c).trans (stack_diag c q)).rectangular,cap_order c h.2⟩

end SmithLayers.Tensor
