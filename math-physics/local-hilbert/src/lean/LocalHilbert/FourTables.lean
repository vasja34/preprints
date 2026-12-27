module

public import LocalHilbert.FourWeights

/-! Four short tables with an exact integer verification. The integers used by
the large check are first tested against each individual sum of parity votes. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Four
open Finset

def meanTest : Weights := ![1,0,3,0,3,0,3,2,3,0,1,0,1,4,1]
def floorTest : Weights := ![1,0,15,0,15,0,15,14,15,0,1,0,1,28,1]
def meanMap : Weights := ![2,2,1,0,1,0,2,0,2,2,3,0,3,2,2]
def floorMap : Weights := ![17,17,1,0,1,0,17,0,17,17,18,0,18,17,17]

theorem counts : ∑ j, meanTest j = 22 ∧ ∑ j, floorTest j = 106 := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem caps : ∀ i j, totalVotes meanMap (dyad (u i) (phi j)) ≤ 96 ∧
    30 * direct (dyad (u i) (phi j)) + totalVotes floorMap (dyad (u i) (phi j)) ≤ 696 := by
  decide +kernel

theorem partners :
    totalVotes meanMap 1 = 240 ∧ totalVotes meanMap X = 210 ∧ totalVotes meanMap (1+X) = 210 ∧
    30 * direct 1 + totalVotes floorMap 1 = 1590 ∧ 30 * direct X + totalVotes floorMap X = 1590 ∧
    30 * direct (1+X) + totalVotes floorMap (1+X) = 1590 := by decide +kernel

def fetch (n : ℕ) (i : Fin 16) : ℕ := (n >>> (16*i.val)) % 65536

/-- Two exact costs packed with radix 512. The entry at code x occupies bits 16x to 16x+15. -/
def dualTable : Fin 15 → ℕ := ![
  54299959140228959615753644886250243122732128333902709753980680275670804201472,
  79635772843779620847359957340895877548022569188673872412594259912010463444992,
  54299185934857679574774335667311104990778073510848304105928410648421950554112,
  28962985637469989065347529564598300771978034913174647388368403883126784786432,
  54299572534593662664687102172934050068893664516460745159738783415619828580352,
  28962985631570855228724525989907263587237849896102739015825557242300789686272,
  54299572540492976528587918553496352714306397293713315699239066071060714094592,
  54299572534593752676952488489754948848791354958215396877657927902605219725312,
  28962985637469899053082143248142961385283217013959525770641471710293289336832,
  54299572540492886513575516020741234211489759629109257267764453255797455716352,
  28962985631570945242559953987705684311768447095180032235797456842330987036672,
  54299185928958558617390593977907734993995504039181090140000414803029457108992,
  79635772844623854698904642443776797275540452189967129651627167694441027469312,
  54299627862303357495796463532841093827570518876352615852198638269799754104832,
  57925529323053338098055095018580483750531298850954151920586351012456663089152]

def total (t : Fin 15 → ℕ) (a b c d : Fin 16) : ℕ :=
  fetch (t 0) (a) +
  fetch (t 1) (b) +
  fetch (t 2) (a ^^^ b) +
  fetch (t 3) (c) +
  fetch (t 4) (a ^^^ c) +
  fetch (t 5) (b ^^^ c) +
  fetch (t 6) (a ^^^ b ^^^ c) +
  fetch (t 7) (d) +
  fetch (t 8) (a ^^^ d) +
  fetch (t 9) (b ^^^ d) +
  fetch (t 10) (a ^^^ b ^^^ d) +
  fetch (t 11) (c ^^^ d) +
  fetch (t 12) (a ^^^ c ^^^ d) +
  fetch (t 13) (b ^^^ c ^^^ d) +
  fetch (t 14) (a ^^^ b ^^^ c ^^^ d)

def diag (a b c d : Fin 16) : ℕ :=
  (a.val ^^^ (b.val >>> 1) ^^^ (c.val >>> 2) ^^^ (d.val >>> 3)) % 2

def accepts (s x y : ℕ) : Prop :=
  48 * (x+y+(x ^^^ y)) ≤ s % 512 ∧ 216*x + 240*(y+(x ^^^ y)) ≤ s / 512

instance acceptsDecidable (s x y : ℕ) : Decidable (accepts s x y) := by unfold accepts; infer_instance


set_option maxHeartbeats 6000000 in
theorem table_eq : ∀ i j, fetch (dualTable i) j =
    charge meanTest i (u j) + 512 * charge floorTest i (u j) := by decide +kernel

theorem small_row : ∀ i j, charge meanTest i (u j) ≤ 16 := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem exhaust : ∀ a b c d : Fin 16,
    accepts (total dualTable a b c d) (diag a b c d) (diag b c d (a ^^^ b)) := by
  decide +kernel

end LocalHilbert.Four
