import Kernels.FA4SplitContext.FVisitShape

/-! # Returning the mailbox slot -/
namespace Lachesis.FA4SplitContext.Tile.Visit
open Front Flow
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record}

theorem sent (H : History c S p f a) (ht : t.1.val = 1)
    (base : Live.Known fixed 0 s) (step : Next (S.prog.env t) s r z)
    (here : last.contains s.pc) :
    (release s.pc (shared t.2.1.val 2376 8)).shape 0 r := by
  have cert := List.all_eq_true.mp give_sites s.pc (by simpa using here)
  obtain ⟨_,code,_⟩ := decoded_step H ht step
  unfold checkGive at cert
  split at cert
  · rename_i x d count tx eq
    rw [eq] at code
    simp only [Bool.and_eq_true,atFixed,decide_eq_true_eq] at cert
    obtain ⟨⟨ha,hn⟩,htx⟩ := cert
    let e := S.prog.env t
    let i : Instr Reg := .arrive (.strong (.relaxed,.release) .cta) (.sp .shared) x d count tx
    let bytes := shared t.2.1.val 2376 8
    have hit (u : Told) (v : Pick) :
        Instr.step e s u v i =
          some (⟨[[.acc ⟨bytes,.rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) (u.own 0)⟩]],[]⟩,
            (s.set x (Phase.state (u.own 0) (v.num 0))).adv) := by
      have addr : s.val e d = some 3400 := base.knows.opd (text H ht) ha
      have one : s.val e count = some 1 := base.knows.opd (text H ht) hn
      have zero : s.val e tx = some 0 := base.knows.opd (text H ht) htx
      have mem : e.mbar (.sp .shared) 3400 = some bytes := (mail H ht).empty
      simp only [i,Instr.step,addr,mem,one,zero,Option.bind_eq_bind,Option.bind_some,
        show mbCount (1 % 2^32) = some ⟨1,by decide⟩ from rfl]
      try rfl
    have can : Can e s i := ⟨.all,.all,_,_,hit _ _⟩
    obtain ⟨u,v,h⟩ := took code rfl (Combine.Control.real step (can.valid code rfl))
    rw [hit] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨_,rfl⟩
  contradiction

end Lachesis.FA4SplitContext.Tile.Visit
