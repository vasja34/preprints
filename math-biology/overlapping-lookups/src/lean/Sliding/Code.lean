import Sliding.Splice

namespace Sliding
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- sec:object|Frozen standard AAs row packed as low-to-high digits in base 32 -/
def standard : ℕ := 482319521786428935302686792533004668176023974299452023262315716854385869410445587243759291478214

/-- sec:object|Indexed lookup with digits TCAG and the last letter fastest -/
def code (a b c : Fin 4) := standard / (32 ^ (16*a.val + 4*b.val + c.val)) % 32

/-- thm:pair|The second reply recognizes G at its first base -/
def middle (u v : ℕ) : Fin 4 :=
  if u == 19 || u == 0 then
    if [1,4,5,7,22].contains v then 3 else if u == 19 then 1 else 2
  else if [6,12,9,22,13].contains u then 0
  else if [16,20,1].contains u then 1
  else if [25,8,17,14,11,4,5].contains u then 2
  else 3

/-- thm:pair|All 256 four-letter inputs have the stated middle base decoder -/
theorem adjacent : ∀ a b c d : Fin 4, middle (code a b c) (code b c d) = b := by
  decide +kernel

/-- thm:pair|Equal pairs agree at the second base on row one -/
theorem fixed : Fixes code := by
  intro a b c d e f g h u v
  exact (adjacent a b c d).symm.trans (by rw [u,v,adjacent])

/-- thm:pair|Finite check of first-letter exchange at a shared second base -/
theorem corners : ∀ a b c d e g h : Fin 4, code a b c = code e b g →
    code b c d = code b g h → code a b g = code e b g := by
  decide +kernel

/-- thm:pair|The standard table satisfies both local hypotheses -/
theorem rectangle : Rect code := by
  refine ⟨fixed,?_⟩
  intro a b c d e f g h u v
  have eq := fixed a b c d e f g h u v
  subst f
  exact corners a b c d e g h u v

/-- thm:local|Unbounded standard-row recognition from consecutive feasible triples -/
theorem recognize (y : ℕ → ℕ) (m : ℕ) (h : 3 ≤ m) :
    (∃ x, Fits code y m x) ↔ ∀ i, i+3 ≤ m → Block code y i 3 := by
  have t := triples code rectangle y (m-3)
  rw [Nat.sub_add_cancel h] at t
  exact t.trans ⟨fun a i k => a i (by omega),fun a i k => a i (by omega)⟩

end Sliding
