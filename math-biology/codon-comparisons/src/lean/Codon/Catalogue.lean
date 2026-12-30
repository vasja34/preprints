import Codon.Feedback

namespace Codon
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

/-- thm:feedback|The 25 frozen representatives in increasing ID order excluding 11 and 28 -/
def book (i : Fin 25) : ℕ :=
  ([482319521786428935302686792533004668176023974299452023262315716854385869410445587243759291478214,
    482319521786428935302685767623672169777301546224517181631414380826996576941091001396112213291206,
    482319521786428935302686792533004668176023980285762729769694069817006079570282161685634938712262,
    482319521786428935302686792533004668176023974299452023262315716854385869437599194520259751456966,
    482319521786428935302686849472412029198175226622498593555154052538327964649183523121784293830854,
    482319521786428935302686792533004668176023974299452023262315716854385869410446218873607030190278,
    482319521786428935302686849472416965711847184254314351955323371627549838050885175350674643628230,
    482319521786428935302686792533004668176023974299452023262315716854385869413987362105911525388486,
    482319521786428935302686792533004668176023974299452023262315716854663167979245512425336695304390,
    482319521786428935302686166199523696932360270581668228129634259878539719780914562031886137700550,
    482319521786428935302686849472416965711847184254314351955323371627549838050885203498172314693830,
    482319521786428935302686792533004668176023974299452023262315716854385869410446199733308613865670,
    482319521786428935302686792533004668176023974299452023262315716854385869410446019589323519045830,
    482319521786428935302686849472416965711847190240625058462701724589842912856780423861374339657926,
    482319521786428935302686792533004668176023974299452023262315716854385869410446019589303117951174,
    482319521786428935302686792533004668176023974299452023262315716854385869410445587243759291465926,
    482319521786428935302686407760645834602092824811812701318146742705060670938548744209534274646214,
    482319521786428935302686792533004668176023974299452023262315716854385869418709728588781170602182,
    482319521786428935302686792533004668176023974299452023262315716853950114516617133386994799751366,
    482319521786428935302686792533004668176023974299452023262315716854385869437599826150107490169030,
    482319521786428935302686792533004668176023974299452023262315716854385869410446516111182436643014,
    482319521786428935302686792533004668176023974299452023262315716854385869410445773017243920511174,
    482319521786428935302686792533004668176023974299452023262315716854385869437599380293744380489926,
    482319521786428935302686792533004668176023974299452023262315716854385869410446415906090727649478,
    482319521786428935302686407760645834602092824811812701318146742705060670938548772357031945711814] : List ℕ)[i.val]?.getD 0

/-- sec:cost|The reply digit at a codon address, least significant first -/
def digit (q x : ℕ) := q / 32^x % 32

/-- sec:cost|One indexed equality bit of a complete row, with a redundant copy at the opposite endpoint -/
def row (q : ℕ) (m x : Fin 64) := decide (digit q x.val = digit q (x.val ^^^ m.val))

/-- thm:feedback|Lookup by branching on selected coordinates of at most four distinct rows per path -/
def identify (r : Fin 64 → Fin 64 → Bool) : ℕ :=
  (if r 1 14 then
    (if r 1 34 then
      (if r 1 42 then
        (if r 16 2 then
          (if r 16 46 then
            9 else
            (if r 2 44 then
              4 else
              1)) else
          2) else
        13) else
      (if r 1 10 then
        (if r 1 42 then
          (if r 1 46 then
            (if r 16 10 then
              19 else
              (if r 48 10 then
                22 else
                3)) else
            16) else
          6) else
        (if r 1 42 then
          24 else
          10))) else
    (if r 1 10 then
      (if r 1 18 then
        (if r 1 2 then
          (if r 2 8 then
            20 else
            (if r 2 12 then
              7 else
              (if r 48 10 then
                21 else
                (if r 48 14 then
                  17 else
                  (if r 4 10 then
                    0 else
                    5))))) else
          15) else
        (if r 20 7 then
          8 else
          18)) else
      (if r 1 6 then
        (if r 4 11 then
          23 else
          (if r 8 3 then
            12 else
            11)) else
        14)))

/-- thm:feedback|The displayed procedure returns each representative on its actual row answers -/
theorem read_all : ∀ i : Fin 25, identify (row (book i)) = i.val := by decide +kernel

/-- thm:feedback|The 25 literal choices have distinct equality transcripts -/
theorem distinct_records (i j : Fin 25) (h : row (book i) = row (book j)) : i = j := by
  apply Fin.ext
  rw [← read_all i, ← read_all j, h]

/-- thm:feedback|Indices of the five hard representatives with catalogue IDs 1, 4, 6, 10, 25 -/
def hard (i : Fin 5) : Fin 25 :=
  if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 5 else if i = 3 then 7 else 17

/-- thm:feedback|The five representatives are distinct -/
theorem hard_injective : ∀ i j : Fin 5, hard i = hard j → i = j := by decide +kernel

/-- thm:feedback|A possible exceptional index for each mask, with a harmless choice on uninformative rows -/
def exceptAt (m : Fin 64) : Fin 5 :=
  if m.val = 1 then 1 else if m.val = 2 ∨ m.val = 3 then 3
  else if m.val = 16 ∨ m.val = 17 then 2
  else if 48 ≤ m.val ∧ m.val ≤ 51 then 4 else 0

/-- thm:feedback|All row bits supplied by a hard representative -/
def hardRows (i : Fin 5) := row (book (hard i))

/-- thm:feedback|A majority reply on the five hard possibilities -/
def usual (m : Fin 64) := hardRows (if exceptAt m = 0 then 1 else 0) m

/-- thm:feedback|All nonexceptional members agree at every indexed coordinate of every mask -/
theorem one_exception : ∀ (i : Fin 5) (m x : Fin 64), i ≠ exceptAt m →
    hardRows i m x = usual m x := by decide +kernel

/-- thm:feedback|Any three adaptive choices leave two different hard representatives with the same transcript -/
theorem obstruction (a : Fin 64) (b : (Fin 64 → Bool) → Fin 64)
    (d : (Fin 64 → Bool) → (Fin 64 → Bool) → Fin 64) :
    ∃ i j, hard i ≠ hard j ∧ Trace hardRows a b d i = Trace hardRows a b d j := by
  obtain ⟨i,j,h,t⟩ := three_fail hardRows exceptAt usual
    (fun k m ne => funext (fun x => one_exception k m x ne)) a b d
  exact ⟨i,j,fun u => h (hard_injective i j u),t⟩

end Codon
