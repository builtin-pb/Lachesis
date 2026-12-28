import Kernels.FA4SplitContext.MatrixRole
import Kernels.FA4SplitContext.MatrixWalk
import Kernels.FA4SplitContext.MapProtectDomains

/-! # W12's load replies, and the common ordinal table

The two scan inputs come from scheduler publication and immutable
prefixes. The only other input before the issue loop is the tensor
handle at 312, following barrier 2. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open W15 (Script Role Table OfferAt)
open Dispatch (Location)

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {u v : List OfferAt} {es xs : List (Entry Location)}
  {pc x i b m : Nat} {K : Table} {value : Nat → Nat} {winner : Fin 32}

def agenda (u : List OfferAt) (accept : List (Entry Location) → Prop) : Table where
  site m := if m < 6 then (W15.opening 12 m).1 else ((u[m-6]?).getD (0,fun _ => 0)).1
  value m := if m < 6 then (W15.opening 12 m).2 else ((u[m-6]?).getD (0,fun _ => 0)).2
  accepts := accept

noncomputable def boot (c : FA4SplitContext.Call) (t : S.Thread) :=
  start :: (arguments c t ++ prologue (S.prog.env t) (some 1,.wg t.2.1.val (t.2.2.val/128)) 12)

variable {accept : List (Entry Location) → Prop}
  (F : Frame H) (D : W15.Domains H) (R : ∀ t : S.Thread, t.1.val = 1 → Corr.Receipt H t)
  (ht : t.1.val = 1)

include ht in
theorem Tracks.startup (A : Tracks H t u es) :
    Script H t (agenda (u ++ v) accept) (6+u.length) 0 (boot c t ++ es) := by
  unfold boot
  rw [← List.cons_append]
  refine ((W15.start H ht).append (W15.prologue H (w:=12) ?_ ?_)).append (A _ 6 ?_)
  · intro j hj; simp [agenda,hj]
  · intro j hj; simp [agenda,hj]
  intro j o get
  have lt := (List.getElem?_eq_some_iff.mp get).1
  simp [agenda,show ¬6+j < 6 by omega,List.getElem?_append_left lt,get]

noncomputable def beforeRead (c : FA4SplitContext.Call) (t : S.Thread) :=
  boot c t ++ [read 1360 (params t 17) c.batch,
    collective (S.prog.env t) 1362 (Nat.pair 512 1336) (grant (S.prog.env t) t.2.1.val),
    named (S.prog.env t) 1363 2 416 true]

include ht in
theorem before_read (H : History c S p f a) :
    Script H t (agenda grantOffers accept) 8 0 (beforeRead c t) :=
  Tracks.startup (u:=grantOffers) (v:=[]) ht (.load (W15.fixed H ht (.inr (.inl ⟨rfl,rfl⟩))) .alloc)

def scanOffers (c : FA4SplitContext.Call) : List OfferAt :=
  (1406,supplied c c.q) :: (List.range 6).map (W15.round 1428 4 (c.contribution 0))

include ht F D in
theorem Tracks.scan :
    Tracks H t (scanOffers c) (Matrix.scan (S.prog.env t) (words c p.ℓ) (params t) c) := by
  have initial : Tracks H t [(1406,supplied c c.q)] (inputs (S.prog.env t) (words c p.ℓ) c) := by
    have selected : Tracks H t [] (countRead (words c p.ℓ) c (S.prog.env t).lane) := by
      unfold countRead
      split
      next h => exact .load (W15.count F D ht h _) .nil
      exact .nil
    unfold inputs fetch
    split
    next h => exact .load (W15.query F D ht h _) (.swap selected)
    exact .swap selected
  refine initial.append (.load (W15.fixed H ht (.inl ⟨rfl,rfl⟩)) ?_)
  exact .swap (.swap (.swap (.swap (.swap (.swap .nil)))))

def acquireOffers : List OfferAt := grantOffers ++ [(1369,fun _ => loQ 1 0)]

include ht in
theorem Tracks.acquire (zero : H.Forced t (read 1364 (shared t.2.1.val 312 4) 0)) :
    Tracks H t acquireOffers (Matrix.acquire (S.prog.env t) t.2.1.val c.batch (params t)) := by
  refine .load (W15.fixed H ht (.inr (.inl ⟨rfl,rfl⟩))) ?_
  exact Tracks.alloc.append (.load zero (.swap .nil))

def choiceOffers (c : FA4SplitContext.Call) (b : Nat) : List OfferAt :=
  (1526,fun i => ind (i < b)) :: ((if b = 0 then [] else [(1532,scanned (c.contribution 0))]) ++
    [(1535,pairs c 0),(1536,counts c 0)])

include ht in
theorem Tracks.choices (H : History c S p f a) :
    Tracks H t (choiceOffers c b) (Matrix.choices (S.prog.env t) c (params t) b) := by
  refine .load (W15.fixed H ht (.inr (.inl ⟨rfl,rfl⟩))) (.swap ?_)
  have rest : Tracks H t [(1535,pairs c 0),(1536,counts c 0)]
      [read 1534 (params t 18) c.splits,exchange (S.prog.env t) 1535 (pairs c 0),
       exchange (S.prog.env t) 1536 (counts c 0)] :=
    .load (W15.fixed H ht (.inr (.inr ⟨rfl,rfl⟩))) (.swap (.swap .nil))
  cases b
  · exact rest
  exact .swap rest

include ht F R

open Exec in
theorem key (hb : b ≤ c.batch) (pc : Nat) :
    H.Forced t (read pc (words c p.ℓ .cuK b) (c.k b)) := by
  rintro i m r _ ⟨v,rfl⟩ vis
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
  have raw : H.X.ev e = .own t (t,i) 0
      (.acc ⟨(arrayBytes c p.ℓ .cuK (4*b) 4).map (some t.1.val,·),.read .weak .ret v⟩) := by
    rw [ht]; exact ev
  have size : 4*b+4 ≤ c.bytes .cuK := by change 4*b+4 ≤ 4*(c.batch+1); omega
  have val := H.prefix_load (x:=.cuK) (by simp) hb raw (by
    intro w l rf
    obtain ⟨wr,_,hw,hl⟩ := H.ok.wf.rf_wf _ _ _ rf
    rw [In,H.array_fp size raw] at hl
    obtain ⟨l,here,rfl⟩ := List.mem_map.mp hl
    exact not_written F (.inr rfl) hb (W15.private_word F R (by simp) size) w l wr hw here)
  rw [val]; rfl

theorem Tracks.offsets (hb : b < c.batch) :
    Tracks H t [] (Matrix.offsets c (words c p.ℓ) b) :=
  .load (key F R ht hb.le _) (.load (key F R ht hb _) .nil)

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tracks.scan
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tracks.offsets
