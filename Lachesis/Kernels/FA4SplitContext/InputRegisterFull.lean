import Kernels.FA4SplitContext.InputThread
import Kernels.FA4SplitContext.SoftAllocation
import Kernels.FA4SplitContext.W15RegLane

/-! # All four roles reach their register adjustment

On a complete script the two stages of warp synchronization agree.
Thus the adjustment produced a register event, including on idle
blocks. Its static address is established separately from the path. -/

namespace Lachesis.FA4SplitContext.Tile.Input.Reg
open Front Flow Prepare
open Dispatch (Location)
open Corr.Fix (FitsRun)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {xs : List (Entry Location)} {n pc : Nat}

private theorem paid (pres : H.Present t) (exit : ∃ q k e, H.X.ev e=.own t q k .exit)
    (yes : FitsRun H t xs n)
    (here : Tile.adjust (S.prog.env t) pc (some 1,.wg t.2.1.val (t.2.2.val/128)) ∈ xs) :
    ∃ e, W15.RegisterEvent H t pc e := by
  obtain ⟨A⟩ := yes.complete exit
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp here
  obtain ⟨r,hr,shape,reply⟩ := A.visit hi
  obtain ⟨s,u,hs,_,rfl|⟨rfl,fail⟩⟩ := shape
  · obtain ⟨e,ev⟩ := pres (j:=0) (k:=2) (i:=A.pos i)
      (x:=.acc ⟨[(some 1,.wg t.2.1.val (t.2.2.val/128))],
        .rmw .weak (.wg pc ((S.prog.env t).tid%wgThreads) (S.prog.env t).wgLanes)
          none (u.own 2)⟩) (by rw [ownAt,hr]; rfl)
    exact ⟨e,_,_,_,ev⟩
  have got := reply _ _ u.ins rfl
  have agree : Compatible pc (fun _ => 0) u.ins := fun j _ h =>
    Option.some.inj (h.symm.trans (got j))
  rw [agree.site hs] at fail
  contradiction

private theorem checked {z : State} (P : Combine.Path H t xs z n)
    (last : (∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) →
      P.post = []) : FitsRun H t xs n := by
  refine ⟨_,P,?_⟩
  intro r hr vis
  have eq := last (fun _ hr' => Option.some.inj (hr.symm.trans hr') ▸ vis)
  simp [P.steps_eq,eq] at hr

variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  (C : Soft.Certified H) (K : Corr.Fix.Certified H) (ht : t.1.val=1)
  (pres : H.Present t) (exit : ∃ q k e, H.X.ev e=.own t q k .exit)
include F D G ht pres exit

private theorem relay_paid (hw : t.2.2.val/32=13) :
    ∃ e, W15.RegisterEvent H t 180 e := by
  have adj : W15.adjustment t ∈ Relay.setup c p f t := by
    simp [W15.adjustment,Relay.setup,Relay.opening]
  obtain ⟨z,run⟩ := H.issued.1 t
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
    obtain ⟨P⟩ := Prepare.segment (Relay.active_warp H ht hw hb lo hi) run
    exact paid pres exit (checked P (W15.Relay.live F D G ht hw hb lo hi P))
      (List.mem_append_left _ adj)
  obtain ⟨P⟩ := Prepare.segment (Relay.idle_warp H ht hw idle) run
  exact paid pres exit (checked P (W15.Relay.resting F D ht hw idle P))
    (List.mem_append_left _ adj)

include R

private theorem loader_paid (hw : t.2.2.val/32=14) :
    ∃ e, W15.RegisterEvent H t 180 e := by
  have adj : W15.adjustment t ∈ Loader.opening c p f t := by
    simp [W15.adjustment,Loader.opening,loaderStart,prologue]
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
    exact paid pres exit (Loader.live_path F D G R ht hw hb lo hi)
      (List.mem_append_left _ (List.mem_append_left _ adj))
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨P⟩ := Prepare.segment (Loader.idle_loader H ht hw idle) run
  exact paid pres exit (checked P (W15.Loader.resting F D ht hw idle P))
    (List.mem_append_left _ adj)

private theorem matrix_paid (hw : t.2.2.val/32=12) :
    ∃ e, W15.RegisterEvent H t 180 e := by
  have adj : W15.adjustment t ∈ Matrix.opening c p t := by
    simp [W15.adjustment,Matrix.opening,prologue]
  obtain ⟨_,_,_,P,ok,⟨_,rfl⟩|⟨b,hb,_,_,rfl⟩⟩ :=
    Matrix.visible F D G R ht hw (Matrix.handles F t.2.1.val)
  · exact paid pres exit ⟨_,P,ok.checked⟩ (List.mem_append_left _ adj)
  refine paid pres exit ⟨_,P,ok.checked⟩ ?_
  unfold Matrix.working
  iterate 5 apply List.mem_append_left
  exact adj

include C K

theorem reached (hw : t.2.2.val/32<15) : ∃ pc e, W15.RegisterEvent H t pc e := by
  by_cases w : t.2.2.val/32=14
  · exact ⟨_,loader_paid F D G R ht pres exit w⟩
  by_cases u : t.2.2.val/32=13
  · exact ⟨_,relay_paid F D G ht pres exit u⟩
  by_cases m : t.2.2.val/32=12
  · exact ⟨_,matrix_paid F D G R ht pres exit m⟩
  obtain ⟨first,second,last,tail,n,_,run⟩ := Soft.leading C K ht (by omega)
  exact ⟨second,paid pres exit run (List.mem_append_right _ (.tail _ (.head _)))⟩

end Lachesis.FA4SplitContext.Tile.Input.Reg

#print axioms Lachesis.FA4SplitContext.Tile.Input.Reg.reached
