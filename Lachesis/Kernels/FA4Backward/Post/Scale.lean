import Kernels.FA4Backward.Post.Actions

/-! # Enter, broadcast, read and convert one 128-element row -/

namespace Lachesis.Backward.Post
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread} {x : Grad}
  {endLog : List Record → Prop} {n : Nat} {f : List Act}

structure Scaled where
  base : Told
  answers : Nat → Told
  picks : Nat → Pick
  products : Nat → Nat
  pairs : Nat → Nat

def Scaled.raw (z : Scaled) := loadRaw z.answers z.picks

def Scaled.Good (x : Grad) (z : Scaled) := ConvertTrace (Call.postScale x) z.raw z.products z.pairs

def Scaled.log (D : Setup S) (x : Grad) (t : S.Thread) (z : Scaled) :=
  loadLog D x t z.answers 32 ++ [announce x t z.base,Entry.start]

def beginning (f : List Act) := Act.start :: .sync :: ((List.range 32).map Act.load ++ f)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem scaleQ (h : Active D .q t)
    (cont : ∀ z : Scaled, z.Good .q →
      (script D .q t endLog).Walk t (fun _ => True) n 260 1
        (converted 42 z.pairs ++ queryRegs D t) f (z.log D .q t)) :
    Sim (S.prog.env t) (fun _ _ => True) ((script D .q t endLog).plan t)
      (n+262) (S.prog.env t).start (beginning f,[]) := by
  let p := script D .q t endLog
  have tx := h.query_text
  refine Entry.dq (n:=n+249) (K:=fun _ => True) (q:=(Act.sync :: ((List.range 32).map Act.load ++ f),[Entry.start]))
    D h.launch (accepts p t) trivial ⟨some .start,rfl,rfl,rfl,rfl,trivial,rfl⟩ ?_
  intro u v
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=1024) rfl ?_
  refine Script.shfl (p:=p) (a:=.sync) (n:=n+247) tx rfl rfl (x:=1024) rfl
    (idx_zero t) rfl (fun z => ⟨z,rfl⟩) (fun _ ok => Broadcast.shfl ok) ?_
  intro b y got ok
  have he : y = 1024 := (Offer.mk.inj (Option.some.inj
    (got.symm.trans (Broadcast.value (u:=b) ok 0)))).2
  subst y
  refine firstQ (n:=n+225) (u:=u) (v:=v) h ?_
  refine loadsQ (n:=n+193) (a:=Act.load) h rfl (fun _ _ => rfl)
    (fun _ hj u => ⟨hj,u,rfl⟩) ?_
  intro us vs
  refine convertQ (n:=n) tx (loadRaw us vs) (scale:=Call.postScale .q) rfl (query_range D t) ?_
  intro y r good
  exact cont ⟨b,us,vs,y,r⟩ good

theorem scaleKV (h : Active D x t) (hx : x ≠ .q)
    (cont : ∀ z : Scaled, z.Good x →
      (script D x t endLog).Walk t (fun _ => True) n 251 1
        (converted 33 z.pairs ++ keyRegs D x t) f (z.log D x t)) :
    Sim (S.prog.env t) (fun _ _ => True) ((script D x t endLog).plan t)
      (n+253) (S.prog.env t).start (beginning f,[]) := by
  let p := script D x t endLog
  have tx := h.kv_text hx
  obtain ⟨later,shape,pr⟩ := h.kv_launch hx
  refine Entry.kv (n:=n+241) (K:=fun _ => True) (q:=(Act.sync :: ((List.range 32).map Act.load ++ f),[Entry.start]))
    D hx later shape pr (accepts p t) trivial ⟨some .start,rfl,rfl,rfl,rfl,trivial,rfl⟩ ?_
  intro u v
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=1024) rfl ?_
  refine Script.shfl (p:=p) (a:=.sync) (n:=n+239) tx rfl rfl (x:=1024) rfl
    (idx_zero t) rfl (fun z => ⟨z,by rw [broadcastSite,ite_eq_right hx]⟩)
    (fun _ ok => Broadcast.shfl ok) ?_
  intro b y got ok
  have he : y = 1024 := (Offer.mk.inj (Option.some.inj
    (got.symm.trans (Broadcast.value (u:=b) ok 0)))).2
  subst y
  refine firstKV (n:=n+225) (u:=u) (v:=v) h hx ?_
  refine loadsKV (n:=n+193) (a:=Act.load) h hx rfl (fun _ _ => rfl)
    (fun _ hj u => ⟨hj,u,rfl⟩) ?_
  intro us vs
  refine convertKV (n:=n) tx (loadRaw us vs) (scale:=Call.postScale x) rfl (key_range D x t) ?_
  intro y r good
  have go := cont ⟨b,us,vs,y,r⟩ good
  simpa only [Scaled.log,announce,broadcastSite,ite_eq_right hx] using go

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.scaleQ
#print axioms Lachesis.Backward.Post.scaleKV
