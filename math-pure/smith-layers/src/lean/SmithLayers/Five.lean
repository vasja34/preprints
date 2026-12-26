module

public import SmithLayers.Profile
@[expose] public section
namespace SmithLayers
namespace Five

def times (A B : List (List ℤ)) (width : ℕ) :=
  A.map (fun row => (List.range width).map (fun j =>
    (List.zipWith (fun x col => x * col[j]!) row B).sum))

def cut : List (List ℤ) :=
  [[5, 10, 0, 10, 0, 0, 5, 0, 0, 0],
    [10, 45, 5, 120, 30, 5, 210, 80, 25, 5],
    [700, 1575, 35, 1800, 120, 15, 1050, 140, 35, 5],
    [0, 45, 9, 360, 108, 21, 1260, 504, 165, 36]]

def basis : List (List ℤ) :=
  [[5, 0, 0, 0],
    [0, 30, 5, 20],
    [0, 0, 5, 0],
    [0, 0, 0, 3]]

def expand : List (List ℤ) :=
  [[1, 2, 0, 2, 0, 0, 1, 0, 0, 0],
    [-23, -61, -3, -136, -27, -5, -308, -114, -37, -8],
    [140, 315, 7, 360, 24, 3, 210, 28, 7, 1],
    [0, 15, 3, 120, 36, 7, 420, 168, 55, 12]]

def recover : List (List ℤ) :=
  [[1, 0, 0, 0],
    [0, 0, 0, 0],
    [107, 29, 4, 19],
    [0, 0, 0, 0],
    [-107, -29, -4, -19],
    [573, 171, 24, 112],
    [0, 0, 0, 0],
    [0, 0, 0, 0],
    [0, 0, 0, 0],
    [-40, -20, -3, -13]]


set_option maxRecDepth 8000 in
theorem both_directions :
    times basis expand 10 = cut ∧ times cut recover 4 = basis := by
  decide +kernel

theorem profile :
    mass 172 id {2} 1 = 173 ∧ mass 172 id {2} 2 = 346 ∧ mass 172 id {2} 3 = 518 := by
  decide

theorem signed :
    mass 0 (fun i : ℕ => if i = 3 then 2 else 1) {1,2,3} 2 = 4 := by
  decide

theorem three_powers (a : ℕ) : 90 * 3^a = 10 * 3^(a+2) := by ring
end Five
end SmithLayers
