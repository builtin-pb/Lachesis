import Kernels.FA4SplitContext.MapSnapshot
import Kernels.FA4SplitContext.W15LoaderPath
import Proofs.Kit.Flat

/-! # A copy about to run with an in-memory map -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {b x i j k n h q m : Nat}
  {z : State} {w r e : H.E} {l : Location}
  {P : Combine.Path H t (active c p f t b) z 89547}

theorem next_map {d u bar : Src Reg} {cs : List (Src Reg)} {g : Guard Reg}
    {es : List (Entry Location)} {ls : List Location}
    (sim : Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) m (S.prog.env t).start es)
    (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) z)
    (ok : ∀ P : Combine.Path H t es z m, P.post = [])
    (code : (S.prog.env t).code[z.pc]? =
      some (g,.cpBulk (.sp .shared) (.sp .global) d u (.tile [cs]) (some bar) none false))
    (go : g.eval (S.prog.env t) z = some true)
    (addr : z.val (S.prog.env t) u = some x)
    (absent : (S.prog.env t).tmap x = none)
    (mem : (S.prog.flat.env t).bytes (.sp .global) 128 128 x = some ls) :
    ∃ (P : Combine.Path H t es z m) (y : Entry Location) (r : Record)
      (vs : List Location) (v : Val) (rest : List (Access Location Nat .unit)),
      P.post = [] ∧ es[P.done.length]? = some y ∧ y.shape z.meets r ∧
      r.unit = [⟨vs,.read .weak (.feed (.map x)) v⟩::rest] ∧
      ls = vs.map S.host.byte := by
  obtain ⟨P,post,⟨r,s,step⟩,shape⟩ := next_entry sim run (by rw [Exited,code];simp) ok
  simp only [Prog.flat,Rename.bytes] at mem
  obtain ⟨vs,hvs,rfl⟩ := Option.map_eq_some_iff.mp mem
  obtain ⟨told,pick,h⟩ := took code go step
  obtain ⟨⟨rest,copied⟩,_⟩ := Strip.indirect_read (TState.num_of_val addr) absent hvs h
  obtain ⟨y,get,sh⟩ := shape r s step (by rintro rfl; cases copied)
  exact ⟨P,y,r,vs,told.unit 0 0,rest,post,get,sh,copied,rfl⟩

theorem next_width (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (ht : t.1.val = 1) (warp : t.2.2.val/32=14) (present : H.Present t)
    {d u bar : Src Reg} {cs : List (Src Reg)} {g : Guard Reg} {ls : List Location}
    (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) z)
    (code : (S.prog.env t).code[z.pc]? =
      some (g,.cpBulk (.sp .shared) (.sp .global) d u (.tile [cs]) (some bar) none false))
    (go : g.eval (S.prog.env t) z = some true)
    (addr : z.val (S.prog.env t) u = some x)
    (absent : (S.prog.env t).tmap x = none)
    (mem : (S.prog.flat.env t).bytes (.sp .global) 128 128 x = some ls)
    {v : Tmap} (ends : Ends H.X ls n)
    (dec : (S.prog.env t).mapOf n = some v) :
    ∀ ax, v.axes.head? = some ax → ax.stride ≤ 16 := by
  have vis {i r} (hr : (H.runs t)[i]? = some r) : H.Visible t i r :=
    History.Present.visible H present hr
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
    have sim := active_loader H ht warp hb lo hi
    obtain ⟨P,y,r,vs,w,rest,emptyPost,get,sh,unit,rfl⟩ := next_map sim run
      (fun P => checked F D G R ht warp hb lo hi P (fun _ => vis)) code go addr absent mem
    obtain ⟨win,_,rfl,low,high⟩ := Asks.live y (List.mem_of_getElem? get) sh unit
    have L : Lane H t b := ⟨⟨ht,rfl,warp,by rwa [warp] at win⟩,hb,lo,hi,F,D,G,R⟩
    have name : (workspace c p.ℓ t.2.1.val 0 128).map S.host.byte =
        slot c p.ℓ t.2.1.val 0 128 := on_slot H L.small (by decide)
    rw [name] at ends
    rw [Strip.decode H ht,snapshot L present emptyPost get low high ends] at dec
    cases dec
    intro ax head
    cases head
    decide
  have sim := idle_loader H ht warp idle
  obtain ⟨P,y,r,vs,w,rest,emptyPost,get,sh,unit,_⟩ := next_map sim run
    (fun P => W15.Loader.resting F D ht warp idle P (fun _ => vis)) code go addr absent mem
  rw [Quiet.idle _ (List.mem_of_getElem? get) sh] at unit
  cases unit

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.next_width
