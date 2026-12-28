import Kernels.FA4SplitContext.MapUnchanged
import Kernels.FA4SplitContext.CopyPlan
import Kernels.FA4SplitContext.CombineRun

/-! # Only one lane executes both writing intervals, even on a partial path -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {b x : Nat}

def Editor (S : Launches) (f : Launched) (x : Nat) (t : S.Thread) :=
  t.1.val = 1 ∧ t.2.1.val = x ∧ t.2.2.val/32 = 14 ∧
    Fin.ofNat 32 (f.ℓ.leader x 14 full) = (S.prog.env t).lane

theorem Editor.unique (ht : Editor S f x t) (hu : Editor S f x u) : t = u := by
  have same := congrArg Fin.val (ht.2.2.2.symm.trans hu.2.2.2)
  rw [Tile.lane,Tile.lane] at same
  exact AllReduce.thread_ext (ht.1.trans hu.1.symm) (ht.2.1.trans hu.2.1.symm)
    (by have := ht.2.2.1; have := hu.2.2.1; omega)

theorem live_path (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val = 1 → Corr.Receipt H t)
    (ht : t.1.val = 1) (warp : t.2.2.val/32=14)
    (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (b+1)) :
    ∃ z, ∃ P : Combine.Path H t (active c p f t b) z 89547,
      Combine.Checked P (active c p f t b).length := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨P⟩ := Prepare.segment (active_loader H ht warp hb lo hi) run
  refine ⟨_,P,?_⟩
  intro r hr vis
  have end_ := checked F D G R ht warp hb lo hi P (fun r' hr' => Option.some.inj (hr.symm.trans hr') ▸ vis)
  have len := congrArg List.length P.steps_eq
  rw [end_,List.append_nil] at len
  exact (Nat.lt_irrefl _ ((List.getElem?_eq_some_iff.mp hr).1.trans_eq len)).elim

def seeds (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) :=
  copyMap (paramWord t) (fun j => workspace c p.ℓ t.2.1.val (8*j) 8) (f.ℓ.arg 11)

def updates (c : FA4SplitContext.Call) (p f : Launched) (x b : Nat) : List (Entry Location) :=
  replacements (workspace c p.ℓ x 0 128) c f.ℓ b

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1200000 in
theorem itinerary (ne : b ≠ 4294967295) :
    let wins := Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full) = (S.prog.env t).lane
    ∃ l m r : List (Entry Location), Unchanged l ∧ Unchanged m ∧ Unchanged r ∧
      active c p f t b = l ++ (if wins then seeds c p f t else []) ++ m ++
        (if wins then updates c p f t.2.1.val b else []) ++
        [warpSync (S.prog.env t) 1012,fenceAt 1013 (.tmapRelease none)] ++ r := by
  let e := S.prog.env t
  let x := t.2.1.val
  let lead := Fin.ofNat 32 (f.ℓ.leader x (t.2.2.val/32) full)
  let z := (x-c.tickets b) / c.pairs b
  let w := c.width b (c.count b)
  let lo := z%c.count b*w
  let r := segment e lead c p.ℓ f.ℓ x b ((x-c.tickets b)%c.pairs b) (z/c.count b)
    4294967295 lo (min (lo+w) (c.n b))
  let m := loader_scan e c (words c p.ℓ) (params t) ++ choices e c (params t) b ++
    [read 973 (params t 17) c.batch] ++ offsets c (words c p.ℓ) b ++
    [exchange e 990 (fun _ => 0)] ++
    (if lead = e.lane then [mark 993 (.commitGroup true),mark 994 (.asyncWait (.groupRead 0))] else []) ++
    [warpSync e 995, exchange e 996 (fun _ => 0)]
  refine ⟨_,m,r,Unchanged.head (t:=t) (c:=c),?_,?_,?_⟩
  · unfold m
    split <;> simp only [Unchanged.append,Unchanged.cons,Unchanged.scan,Unchanged.choose,
      Unchanged.nil,offsets,Blank.load,Blank.sync,Blank.meeting,Blank.commit,Blank.readers,e,and_self]
  · exact Unchanged.body
  simp only [active,working,opening,loaderStart,prepareSlot,loadTile,changed,if_neg ne,
    group,seeds,updates,m,r,z,lo,w,lead,e,x,List.append_assoc,List.cons_append,List.nil_append]

theorem no_edits (ht : t.1.val=1) (warp : t.2.2.val/32=14) (ne : b ≠ 4294967295)
    (lose : ¬Editor S f t.2.1.val t) : Unchanged (active c p f t b) := by
  obtain ⟨_,_,_,hl,hm,hr,eq⟩ := itinerary (c:=c) (p:=p) (f:=f) (t:=t) ne
  have no : ¬Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full) = (S.prog.env t).lane :=
    fun win => lose ⟨ht,rfl,warp,by rwa [warp] at win⟩
  rw [eq,if_neg no,if_neg no]
  simp only [Unchanged.append,Unchanged.cons,Unchanged.nil,hl,hm,hr,Blank.fence,Blank.sync,and_self]

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.live_path
#print axioms Lachesis.FA4SplitContext.Tile.Loader.itinerary
