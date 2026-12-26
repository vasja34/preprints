module

public import SmithLayers.Pivots
@[expose] public section
namespace SmithLayers
open Pascal
variable {G : Type*} [AddCommGroup G] {n : ℕ}

def heavyTail (n : ℕ) (y z : G) (d : ℕ) := y - (n+(n+1-d)).choose (n+1-d) • z

theorem top_bridge (n d : ℕ) (x y z : G) (p : d ≤ n+1) :
    (n+1).choose d • x + (2*(n+1)).choose d • heavyTail n y z d = 0 ↔
    topRow n (n+1-d) x y z := by
  unfold topRow mult heavyTail
  rw [Nat.choose_symm p, Nat.sub_sub_self p,smul_sub, ← mul_smul,← add_sub_assoc,sub_eq_zero]

theorem low_bridge (n d j : ℕ) (y z : G) (a : j < d) (b : d ≤ n) :
    (2*(n+1)-j).choose (d-j) • heavyTail n y z d = (n+1-j).choose (d-j) • heavyTail n y z j ↔
    lowRow n (n+1-d) (d-j) y z := by
  let h := n+1-d
  let k := d-j
  have c : n+1-j=h+k := by unfold h k; omega
  have u : 2*(n+1)-j=n+1+h+k := by unfold h k; omega
  unfold lowRow heavyTail
  rw [c,u,smul_sub,smul_sub,← mul_smul,← mul_smul,
    tail_product n h k (by unfold k; omega),add_smul, ← Nat.add_assoc n h k]
  rw [sub_eq_iff_eq_add]
  rw [← add_assoc,sub_add_cancel]
  


theorem bridge (n : ℕ) (x y z : G) :
    reduced (n+1) x (heavyTail n y z) ↔ relations n x y z := by
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro h p q
      have e := (top_bridge n (n+1-h) x y z (by omega)).mp (a _ (by omega) (by omega))
      rwa [Nat.sub_sub_self (show h ≤ n+1 by omega)] at e
    · intro h k p t q
      have e := (low_bridge n (n+1-h) (n+1-h-k) y z (by omega) (by omega)).mp
        (b _ _ (by omega) (by omega) (by omega))
      rwa [Nat.sub_sub_self (show h ≤ n+1 by omega),
        Nat.sub_sub_self (show k ≤ n+1-h by omega)] at e
  · rintro ⟨a,b⟩
    exact ⟨fun d p q => (top_bridge n d x y z (by omega)).mpr (a _ (by omega) (by omega)),
      fun j d p q u => (low_bridge n d j y z q (by omega)).mpr (b _ _ (by omega) (by omega) (by omega))⟩

/-- The input still has one unknown per r-set and one equation per omitted set. -/
theorem incidence_system (hn : 3 ≤ n) (X : Mask → G) (y z : G) :
    (∀ d, 0 < d → d < n+1 → ∀ Y ∈ layer (2*(n+1)) d,
      ordinary (n+1) X (heavyTail n y z) Y = 0) ↔
    pivots (n+1) (moment (2*(n+1)) (n+1) X) (heavyTail n y z) ∧
    content (n+1) • moment (2*(n+1)) (n+1) X ∅ = 0 ∧ content (n+1) • (y-z) = 0 ∧
    (content (n+1)*eps n) • z = 0 := by
  rw [pivot_iff,bridge,smith_layers hn]
end SmithLayers
