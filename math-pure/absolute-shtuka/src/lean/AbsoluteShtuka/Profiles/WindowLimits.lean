module

public import AbsoluteShtuka.Profiles.Shifted

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles.Window
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem Filter Topology
variable {T : ClosedSubmoduleSystem} {p : Nat.Primes} (w : Window T p) {i : Type} [Fintype i]
set_option maxHeartbeats 1800000

theorem tube (t : ℝ) {X : T.Sub i} (x : X ∈ T.C i) :
    w.app (T.subInProof t X) = w.app X ⊔ w.scale t ((w.app T.o).pow i) := by
  rw [ClosedSubmoduleSystem.subInProof,w.join x (T.scale_mem_C _ _ h_ss_identity_mem),w.at_base]

theorem limit (S : ℕ → w.D.toSubmoduleSystem.Sub i) (h : ∀ n, S n ∈ w.latt i)
    (e : ∀ n, S n = S (n+1) ⊔ w.scale n ((w.app T.o).pow i)) :
    ∃ X ∈ w.cls i, ∀ n : ℕ, X ⊔ w.scale n ((w.app T.o).pow i) = S n := by
  choose Y m q using fun n => (show ∃ Y ∈ T.L i, w.app Y = S n from h n)
  have k (n : ℕ) : Y n = T.subInProof n (Y (n+1)) := by
    apply w.faithful (lc (m n)) (lc (T.sup_scale_mem_L _ _ (lc (m _))))
    exact (q n).trans ((e n).trans (by rw [← q (n+1)]; exact (w.tube n (lc (m _))).symm)) 
  obtain ⟨Z,z,u⟩ := T.limit Y m k
  refine ⟨w.app Z,⟨Z,z,rfl⟩,fun n => ?_⟩
  rw [← w.tube _ z,show T.subInProof n Z = Y n from u n,q]

theorem rel_tube (s : ℝ) {X Y : T.Sub i} (x : X ∈ T.C i) (y : Y ∈ T.C i) :
    w.D.rel (w.app X ⊔ w.scale s ((w.app T.o).pow i)) (w.app Y ⊔ w.scale s ((w.app T.o).pow i)) =
      T.rel (T.subInProof s X) (T.subInProof s Y) := by
  rw [← w.tube _ x,← w.tube _ y]
  exact w.index (lc (T.sup_scale_mem_L _ _ x)) (lc (T.sup_scale_mem_L _ _ y))

def model : ClosedSubmoduleSystem where
  toLatticeSystem := w.scaled
  C := w.cls
  L_le_C := by rintro i _ _ ⟨X,x,rfl⟩; exact ⟨_,lc x,rfl⟩
  bot_mem' i _ := ⟨_,T.bot_mem' i,w.zero⟩
  map_mem_C := by
    rintro i j _ _ t _ ⟨X,x,rfl⟩
    exact ⟨_,T.map_mem_C _ _ x,w.image t x⟩
  inf_comap_mem_C := by
    rintro i j _ _ t _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    exact ⟨_,T.inf_comap_mem_C _ _ x _ y,w.pull t x y⟩
  directSum_mem_C := by
    rintro i j _ _ _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    exact ⟨_,T.directSum_mem_C _ x _ y,w.direct x y⟩
  scale s _ _ := w.scale s
  scale_mem_C := by
    rintro s i _ _ ⟨X,x,rfl⟩
    exact ⟨_,T.scale_mem_C s _ x,(w.at_scale s x).symm⟩
  scale_eq_shift_neg s i _ X := by
    change w.scale s X.1 = w.scale (- -s) X.1
    rw [neg_neg]
  scale_le := by
    rintro s h i _ _ ⟨X,x,rfl⟩
    rw [w.at_scale s x]
    exact (w.order (T.scale_mem_C _ _ x) x).mpr (T.scale_le s h X x)
  scale_sup_scale := by
    rintro s t i _ _ ⟨X,x,rfl⟩
    change w.scale s (w.app X) ⊔ w.scale t ((w.app T.o).pow i) =
      w.scale s (w.app X ⊔ w.scale (t-s) ((w.app T.o).pow i))
    rw [w.at_scale _ x,← w.tube _ (T.scale_mem_C _ _ x),← w.tube _ x,
      w.at_scale s (X:=T.subInProof (t-s) X) (lc (T.sup_scale_mem_L _ _ x))]
    exact congrArg w.app (T.scale_sup_scale s t X x)
  sup_scale_mem_L := by
    rintro s i _ _ ⟨X,x,rfl⟩
    exact ⟨_,T.sup_scale_mem_L _ _ x,w.tube s x⟩
  rel_eq_iSup_rel_sup_scale := by
    rintro i _ _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    refine (w.index x y).trans ((T.rel_eq_iSup_rel_sup_scale _ x _ y).trans (iSup_congr fun n => ?_))
    have u := (w.rel_tube n ((T.C i).sup_mem x y) y).symm
    rw [w.join x y] at u
    exact u
  limit := w.limit
  tails := by
    rintro i _ _ ⟨X,x,rfl⟩
    refine (T.tails X x).congr fun s => ?_
    change _ = w.D.rel (w.app X) (w.scale (-s) ((w.app T.o).pow i)) +
      w.D.rel (w.scale s ((w.app T.o).pow i)) (w.app X)
    rw [w.at_base,w.at_base,w.index (lc x) (T.scale_mem_C _ _ h_ss_identity_mem),w.index (T.scale_mem_C _ _ h_ss_identity_mem) (lc x)]

#print axioms limit
#print axioms rel_tube
#print axioms model
end AbsoluteShtuka.Profiles.Window
