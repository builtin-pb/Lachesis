import Kernels.SparseAttention.HangCopy
import Kernels.SparseAttention.HangMeet

/-! # The issuing lane's action order -/

namespace Lachesis.SparseAttention.Progress.Course
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m n p r s u e o i j I a b : Nat} {ps : List Point} {q : Tree}
  {xs : List Nat} {acc rot : Bool}

private theorem cp (more : Course H t m ps q) : Course H t m ps (Tree.cp t.1 s i q) := by
  refine issued rfl rfl ?_ more
  rintro _ _ _ rfl
  exact ⟨_,rfl⟩

private theorem qk (more : Course H t m ps q) : Course H t m ps (Tree.qk t.1 s i q) := by
  refine issued rfl rfl ?_ more
  rintro _ _ _ rfl
  exact ⟨_,rfl⟩

private theorem pv (more : Course H t m ps q) :
    Course H t m ps (Tree.pv t.1 s u i acc q) := by
  refine issued rfl rfl ?_ more
  rintro _ _ _ rfl
  exact ⟨_,rfl⟩

private theorem commit (more : Course H t m ps q) :
    Course H t m (give n o e 0 :: ps) (Tree.commit t.1 o e q) := by
  refine issue rfl rfl ?_ more
  rintro _ _ _ rfl
  exact ⟨_,rfl⟩

private theorem load (more : Course H t m ps q) :
    Course H t m (give n (Box.qbar rot) p (1+i) :: ps) (Tree.qLoad k t.1 r s rot i p q) :=
  signal (by simp [Dry,tileRec]) more

private theorem queryStage (more : Course H t m ps q) :
    Course H t m (query p I ++ ps) (Tree.queryStage k t.1 r s p q) := by
  unfold Tree.queryStage Tree.queryCopy query
  refine load (rot := true) (i := 0) (load (rot := true) (i := 1) ?_)
  refine load (rot := false) (i := 0) (load (rot := false) (i := 1) ?_)
  refine load (rot := false) (i := 2) (load (rot := false) (i := 3) ?_)
  refine load (rot := false) (i := 4) (load (rot := false) (i := 5) ?_)
  refine load (rot := false) (i := 6) (load (rot := false) (i := 7) ?_)
  refine arrive (wait (fence (fence (cp (cp (commit ?_))))))
  refine arrive (wait (fence (fence ?_)))
  exact idle (fun _ _ h => cp h) (commit more)

private theorem keyBlock (more : Course H t m ps q) :
    let w := 229488+16*s+8*u
    Course H t m (give a w e 0 :: Progress.wait b w (e+1) :: ps) (Tree.keyBlock t.1 s e u q) :=
  arrive (wait (fence (idle (fun _ _ h => qk h) more)))

private theorem scores (more : Course H t m ps q) :
    Course H t m (score p i j ++ ps) (Tree.scores t.1 p i j q) := by
  unfold Tree.scores Tree.keys score
  refine wait (fence (wait (fence (fence (fence (qk (qk (commit ?_))))))))
  by_cases zero : j = 0
  · simp only [zero,↓reduceIte]
    exact wait (keyBlock (s := i%3) (u := 0) (keyBlock (s := i%3) (u := 1) (commit more)))
  · simp only [zero,↓reduceIte]
    exact keyBlock (s := i%3) (u := 0) (keyBlock (s := i%3) (u := 1) (commit more))

private theorem valuesTile (more : Course H t m ps q) :
    Course H t m (product i n ++ ps) (Tree.valuesTile t.1 (i%3) i acc q) :=
  wait (fence (fence (idle (fun _ _ h => pv (pv h)) (commit more))))

private theorem turns (positive : 0 < j+n) (more : Course H t m ps q) :
    Course H t m ((List.range n).flatMap (fun l => turn p (i+l) (j+l)) ++
      product (i+n-1) (time (i+n)+10) ++ ps) (Tree.turns t.1 p q i j n) := by
  induction n generalizing i j with
  | zero =>
    rw [Tree.turns,Tree.products,ite_eq_right (by omega : ¬ j = 0)]
    exact valuesTile more
  | succ n ih =>
    rw [Tree.turns,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    have eq : (fun a : Nat => turn p (i+a.succ) (j+a.succ)) =
        (fun a => turn p (i+1+a) (j+1+a)) := by
      funext a; congr 1 <;> omega
    rw [eq,show i+n.succ = i+1+n by omega]
    simp only [Nat.add_zero,turn,List.append_assoc]
    have cont := ih (i := i+1) (j := j+1) (by omega)
    simp only [turn,List.append_assoc] at cont
    refine scores ?_
    unfold Tree.products
    by_cases zero : j = 0
    · rw [ite_eq_left zero,ite_eq_left zero]
      exact cont
    · rw [ite_eq_right zero,ite_eq_right zero]
      exact valuesTile cont

private theorem issuerRows : Course H t m ((route k r p I xs).flatMap (issuer k))
    (Tree.issueRows k t.1 r p I xs) := by
  induction xs generalizing r p I with
  | nil => exact exit
  | cons u xs ih =>
    rw [Tree.issueRows,Tree.issueRow,route,List.flatMap_cons,issuer]
    simp only [List.append_assoc,Job.endTile]
    refine nc (queryStage ?_)
    have p0 := turns (H := H) (m := m) (p := p) (i := I) (j := 0) (n := tiles k r)
      (by have := two_le_tiles k r; omega)
      (reply (r := r) (I := I) (p := p) (seat := 256) (raw := u)
        (ih (r := ((clcAnswer k.clusters u).bind id |>.getD 0)) (p := p+1) (I := I+tiles k r)))
    simpa only [Nat.zero_add,List.append_assoc] using p0

theorem electedCall {pc : Nat} (more : Course H t (m+1) ps q) :
    Course H t m (call n :: ps) (Tree.elect t pc q) :=
  fixedMeet (by simp) (by simp) more

theorem issues : Course H t m
    (call 7 :: (if elected t then (work k H.runs t.1).flatMap (issuer k) else []))
    (Tree.issuer t (tasks k H.runs t.1)) := by
  unfold work Tree.issuer
  refine electedCall ?_
  split
  · exact param (param issuerRows)
  · exact exit

end Lachesis.SparseAttention.Progress.Course
#print axioms Lachesis.SparseAttention.Progress.Course.issues
