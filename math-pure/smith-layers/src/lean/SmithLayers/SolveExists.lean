module

public import SmithLayers.BlockSolve

@[expose] public section

noncomputable section
namespace SmithLayers.Controls

open SmithLayers.Integral Matrix
open scoped Classical
variable {B E : Type} [Fintype B] [DecidableEq B] (p : Nat.Primes) (q : B → ℤ) (s : ℕ)
variable [Fintype E] [DecidableEq E]

def change (V : Matrix E B ℤ) (W : Matrix B E ℤ) (v : V * W = 1) (w : W * V = 1) :
    (B → AtTwo p) ≃+ (E → AtTwo p) where
  toFun := act V
  invFun := act W
  left_inv x := by rw [compose,w,identity]
  right_inv x := by rw [compose,v,identity]
  map_add' x y := (asHom V _).map_add x y

/-- A successful clearing always exists, including at rank zero and
with unused rows. Its existence proof need not be used by the rank test. -/
theorem solve_exists {M : Matrix E B ℤ} (g : Smith M q) :
    ∃ k, solved p M (residual p q k) (UnitsAt p q) := by
  obtain ⟨k,V,W,U,T,v,w,u,t,m⟩ := g.1.blocks
  obtain ⟨e,f,a⟩ := block_solved p q k g.2.1
  refine ⟨k,(change p W V w v).trans e,(change p U T u t).trans f,?_⟩
  intro x
  have h : act U (act M x) = act (block q k) (act W x) := by
    rw [← m,← compose,← compose,compose V W,v,identity]
  exact (congrArg f h).trans (a _)

theorem all_inputs (M : Matrix E B ℤ) :
    ∃ (d : B → ℤ) (k : ℕ), Smith M d ∧ solved p M (residual p d k) (UnitsAt p d) := by
  obtain ⟨d,g⟩ := smith_exists M
  obtain ⟨k,h⟩ := solve_exists p d g
  exact ⟨d,k,g,h⟩

end SmithLayers.Controls
