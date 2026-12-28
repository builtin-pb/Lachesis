import Kernels.FA4SplitContext.CorrQueryOther

/-! # Two ten-record Q transfers and the solitary rearm -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
open Front Flow Prepare Tile Loader Strip
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f : Launched} {t : S.Thread}
  {e : Env Reg Location} {winner : Fin 32} {k fk : KLaunch}
  {pc x r h n top i j b prev tx : Nat} {ls : List Location}
  {es xs : List (Entry Location)} {y : Entry Location}

def stage (e : Env Reg Location) (winner : Fin 32) (c : FA4SplitContext.Call)
    (k : KLaunch) (x u r h : Nat) :=
  beginQ e (shared x) winner (1087+45*u) u 0 ++
    queries e winner c k x (1094+46*u) u (r+128*u) h

def extra (e : Env Reg Location) (winner : Fin 32) (x : Nat) :=
  observe 1353 (shared x 8 8) false :: rearm e (shared x) winner

private def early (e : Env Reg Location) (winner : Fin 32) (c : FA4SplitContext.Call)
    (x j : Nat) :=
  let B := shared x
  [observe 1303 (B 2368 8) false,
   Prepare.read4 1304 (B 2384 4) (B 2388 4) (B 2392 4) (B 2396 4) 0 0 c.batch 0,
   release 1306 (B 2376 8),
   observe 1308 (B 256 8) false] ++
  byWinner e winner 1309 (release 1313 (B 264 8)) ++
  [observe 1322 (B (emptyOff j) 8) (Phase.odd .parity (producer j)),
   observe 1331 (B (emptyOff (j+1)) 8) (Phase.odd .parity (producer (j+1))),
   observe 1340 (B (emptyOff (j+2)) 8) (Phase.odd .parity (producer (j+2))),
   observe 1349 (B (emptyOff (j+3)) 8) (Phase.odd .parity (producer (j+3))),
   observe 1351 (B 24 8) false]

private theorem early_clear : Clears (early e winner c x j) := by
  have a := Plain.arrive (t:=x) (pc:=1306) (n:=0) (by decide : 16≤2376)
  have b := Clears.chosen (pc:=1309) (e:=e) (winner:=winner)
    (Plain.arrive (t:=x) (pc:=1313) (n:=0) (by decide : 16≤264))
  simp [early,a,b]

private theorem finish_eq : finish c e winner x j =
    early e winner c x j ++ extra e winner x := by
  simp only [Loader.finish,early,extra,Loader.drain,List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem divide (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) (b : Nat) :
    let x := t.2.1.val
    let e := S.prog.env t
    let w := Fin.ofNat 32 (f.ℓ.leader x (t.2.2.val/32) full)
    ∃ r h left middle,
      Other c p.ℓ f.ℓ x b e w left ∧ Other c p.ℓ f.ℓ x b e w middle ∧
      Loader.active c p f t b = left ++ (stage e w c p.ℓ x 0 r h ++
        (stage e w c p.ℓ x 1 r h ++ (middle ++ extra e w x))) := by
  intro x e w
  let n := x-c.tickets b
  let z := n/c.pairs b
  let h := z/c.count b
  let lo := z%c.count b*c.width b (c.count b)
  let hi := min (lo+c.width b (c.count b)) (c.n b)
  let r := c.q b+n%c.pairs b*256
  let row := c.k b+64*(hi-1)
  let head := Loader.working c p f t b ++ [read 973 (params t 17) c.batch] ++
    Loader.offsets c (words c p.ℓ) b ++
    changed e w (workspace c p.ℓ x 0 128) c f.ℓ b 4294967295
  let left := head ++ beginKV e (shared x) w 1043 0 24576 ++ keys e w c p.ℓ x 1054 0 row h
  let middle := acquireAt c x b 4294967295 ++ beginKV e (shared x) w 1182 1 16384 ++
    values e w c p.ℓ x 1191 f.ℓ b 1 row h ++
    moreKeys c p.ℓ f.ℓ e w x b h (hi-2) (hi-1-lo) 2 0 ++ early e w c x (2+2*(hi-1-lo))
  refine ⟨r,h,left,middle,?_,?_,?_⟩
  · refine Other.append.mpr ⟨Other.append.mpr ⟨.plain ?_,.begin_⟩,.key⟩
    simp [head,Clears.head,Loader.offsets,Clears.change]
  · have acquired : Clears (acquireAt (L:=Location) c x b 4294967295) := by
      unfold acquireAt
      split <;> simp
    simp only [middle,Other.append,Other.plain acquired,Other.begin_,
      Other.value (by decide : 1191≤1191) (by decide),Other.loop,Other.plain early_clear,and_self]
  simp only [Loader.active,loadTile,Loader.segment,Loader.copies,finish_eq,left,middle,head,
    stage,w,e,x,h,z,n,hi,lo,r,row,List.append_assoc,List.cons_append,List.nil_append]
  rfl

end Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query.divide
