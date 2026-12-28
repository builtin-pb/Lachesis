import Kernels.FA4SplitContext.CopyProgressHead
import Kernels.FA4SplitContext.CopyProgressBody
import Kernels.FA4SplitContext.MatrixProgressWait

/-! # Tests and meeting ranks for every lane of warp 14 -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare
open Dispatch (Location)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t v : S.Thread} {B : Block c}
  {R : Runner H B t} {n j : Nat} {s : Entry Location}

def base (B : Block c) := startAt B.b+4

structure InWarp (R : Runner H B t) (v : S.Thread) : Prop where
  launch : v.1.val=1
  cta : v.2.1.val=t.2.1.val
  warp : v.2.2.val/32=14

theorem main (R : Runner H B t) : InWarp R t :=
  ⟨R.lane.editor.1,rfl,R.lane.editor.2.2.1⟩

namespace InWarp
variable (h : InWarp R v)
include h

theorem path : Corr.Fix.FitsRun H v (active c p f v B.b) 89547 :=
  live_path R.lane.frame R.lane.inputs R.lane.setup R.lane.receipts h.launch h.warp B.hb
    (by rw [h.cta];exact R.lane.low) (by rw [h.cta];exact R.lane.high)

theorem script : W15.Script H v (plan c v.2.1.val B.b) (total c v.2.1.val B.b)
    0 (active c p f v B.b) :=
  active_plan R.lane.frame R.lane.inputs R.lane.setup R.lane.receipts h.launch B.hb
    (by rw [h.cta];exact R.lane.high)

theorem factor :
    ∃ xs, active c p f v B.b=front c p f v B.b++xs ∧
      Piece (S.prog.env v) v.2.1.val (base B) (Soft.size B) (base B) xs
        (base B+endAt (Soft.size B)+2) := by
  let e := S.prog.env v
  let w := Fin.ofNat 32 (f.ℓ.leader v.2.1.val (v.2.2.val/32) full)
  have pos := (Soft.extent B H.contract).1
  have eq : Partial.high c B.b B.s-1-Partial.low c B.b B.s+1=Soft.size B := by
    unfold Soft.size at pos ⊢
    omega
  let run := copies e w c p.ℓ f.ℓ v.2.1.val B.b B.m B.h 4294967295
    (Partial.low c B.b B.s) (Partial.high c B.b B.s)
  refine ⟨run ++ finish c e w v.2.1.val (2*Soft.size B),?_,(Piece.body eq).append Piece.last⟩
  have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [R.owner,←h.cta] at ticket
  obtain ⟨_,_,pair,head,split⟩ := ticket
  rw [show 256*B.m/256=B.m by omega] at pair
  rw [show 2*Soft.size B=2+2*(Partial.high c B.b B.s-1-Partial.low c B.b B.s) by omega]
  simp only [active,pair,head,split,loadTile,segment,front,run,e,w,
    List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem step (lo : (startup c f v (v.2.2.val/32)).length≤j)
    (get : (active c p f v B.b)[j]?=some s) :
    Step (S.prog.env v) v.2.1.val (base B) (Soft.size B)
      (meetings ((active c p f v B.b).take j)) s := by
  obtain ⟨xs,walk,ok⟩ := h.factor
  rw [walk] at get ⊢
  by_cases lt : j<(front c p f v B.b).length
  · obtain ⟨tail,eq,peer⟩ := front_steps (c:=c) (p:=p) (f:=f) (b:=B.b) h.warp
    rw [List.getElem?_append_left lt,eq,List.getElem?_append_right lo] at get
    exact .inl (peer _ (List.mem_of_getElem? get))
  rw [List.getElem?_append_right (by omega)] at get
  rw [List.take_append,List.take_of_length_le (by omega),W15.meetings_append,
    front_rank R.lane.frame R.lane.inputs h.launch B.hb]
  exact ok.at_ get

theorem on_start : startup c f v (v.2.2.val/32) <+: active c p f v B.b := by
  obtain ⟨xs,walk,_⟩ := h.factor
  obtain ⟨tail,eq,_⟩ := front_steps (c:=c) (p:=p) (f:=f) (b:=B.b) h.warp
  exact ⟨tail++xs,by rw [walk,eq,List.append_assoc]⟩

end InWarp

theorem team {σ : Stall c S p f a} (R : Runner σ.H B t) (rnd : σ.Round 1) :
    Matrix.Progress.Team σ (InWarp R) (fun v => active c p f v B.b) where
  rnd := rnd
  launch _ h := h.launch
  warp _ _ h hu hx hw := ⟨hu,hx.trans h.cta,hw.trans h.warp⟩
  paths _ h := ⟨_,h.path⟩

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.InWarp.step
