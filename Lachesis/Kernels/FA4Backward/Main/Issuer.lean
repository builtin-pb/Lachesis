import Kernels.FA4Backward.Main.Dispatch
import Kernels.FA4Backward.Main.Handle
import Kernels.FA4Backward.Main.Alloc
import Kernels.FA4Backward.Main.Counted

/-! # Warp twelve around the paired products

Each CTA takes part in allocation and deallocation. Between these
collectives only the even CTA issues the paired products. After the
last barrier 5 sync, all thirty-two lanes signal the other CTA
before the peer is allowed to free its half. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

def held (D : Setup S) (t : S.Thread) : Regs := (654,0)::Init.ready D t

def peerWord (t : S.Thread) := rank t * PTX.ctaSharedWindow + 1024 + 296

def after := fixed ⟨[[.fence .tcAfter]],[]⟩

def close (t : S.Thread) : List Act :=
  [.relinquish t,.barrier t 1596 5 416 true,after,fixed ⟨[[.fence .tcBefore]],[]⟩,
   .broadcast 1600 (block t%2),
   .signal (sharedBytes (other t) 296 8) .cluster .release 0,
   .poll (sharedBytes (block t) 296 8) .cluster false,after,.dealloc t]

private theorem across (h : Active D t) {b : Regs}
    (ha : b.lookup 77 = some (base t+296)) (hr : b.lookup 1187 = some (rank t))
    (cont : (script t done).Walk t (round 2) n 1603 m ((1188,peerWord t)::b) f log) :
    (script t done).Walk t (round 2) (n+1) 1602 m b f log := by
  let i : Instr Reg := .mapa 1188 (.reg 77) (.reg 1187)
  have step (s : State) (hs : At (round 2) s 1602 m b) (u : Told) (v : Pick) :
      Instr.step (S.prog.env t) s u v i =
        some (⟨[],[]⟩,(s.set 1188 (peerWord t)).adv) := by
    simp only [i,Instr.step,TState.val,hs.kn ha,hs.kn hr,Option.bind_eq_bind,Option.bind_some,
      h.mapa (by unfold rank; omega : rank t < 2) (by decide : 296 < 231424)]
    rfl
  refine Go.silent (pc':=1603) (i:=i) h.text rfl rfl (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,eq⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans eq))
  exact ⟨rfl,_,(hs.set _ _).next,cont⟩

theorem release (h : Active D t) :
    Span t 1595 1610 2 2 (held D t) (Init.ready D t) 4 (close t) := by
  intro n m log f done cont
  have flip : AluOp.apply (.xor 32) [block t%2,1] = rank t := by
    unfold rank
    rcases (show block t%2 = 0 ∨ block t%2 = 1 by omega) with e|e <;> rw [e] <;> rfl
  refine relinquish h ?_
  intro u v
  refine barrier h (bid:=5) (w:=true) rfl rfl rfl ?_
  intro a
  refine plain h rfl rfl ?_
  refine plain h rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=block t%2) rfl ?_
  refine announce h rfl rfl rfl (by omega) ?_
  intro w
  refine Go.alu h.text rfl rfl rfl rfl rfl flip ?_
  refine across h rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
  have bound : peerWord t < 2^32 := by unfold peerWord rank PTX.ctaSharedWindow; omega
  refine h.arrive rfl rfl (addr:=peerWord t) ?_ rfl rfl
    (h.cluster_mbar (r:=rank t) (by unfold rank; omega) (p:=296) (by decide) rfl) (by decide) ?_
  · exact congrArg some (ofInt_add (a:=peerWord t) (j:=0) (by omega) bound)
  intro _ _
  refine h.poll rfl rfl (addr:=base t+296) ?_ (parity:=0) rfl
    (h.shared_mbar (p:=296) (by decide) rfl) rfl ?_
  · exact congrArg some (ofInt_add (a:=base t+296) (j:=0) (by omega)
      (h.shared_lt (p:=296) (by decide)))
  intro _
  refine plain h rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=512) rfl ?_
  refine dealloc h rfl rfl ?_
  intro _ _
  exact Go.sel (by trivial) (cont _)

def start (t : S.Thread) : List Act :=
  [.alloc t,.barrier t 762 5 416 true,.handle]

def inputs (D : Setup S) (t : S.Thread) : Regs :=
  [(660,9344),(657,11392)] ++ held D t

theorem acquire (h : Active D t)
    (even : block t%2 = 0 → ∀ l, (script t done).Walk t (round 2)
      n 771 (m+2) (inputs D t) f l)
    (odd : block t%2 ≠ 0 → ∀ l, (script t done).Walk t (round 2)
      n 1516 (m+2) (held D t) f l) :
    (script t done).Walk t (round 2) (n+12) 759 m (Init.ready D t) (start t ++ f) log := by
  have cmp : AluOp.apply (.setp .ne 32 false) [block t%2,0] = ind (block t%2 ≠ 0) := by
    rw [a_ne,Nat.mod_eq_of_lt (by omega : block t%2 < 2^32),Nat.zero_mod]
  refine Go.alu h.text rfl rfl rfl rfl rfl cmp ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=512) rfl ?_
  refine alloc h rfl rfl ?_
  intro _ _ _
  refine barrier h (bid:=5) (w:=true) rfl rfl rfl ?_
  intro _
  refine handle h rfl ?_
  iterate 6 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  by_cases eq : block t%2 = 0
  · refine Go.past h.text rfl rfl (w:=ind (block t%2 ≠ 0)) rfl (by simp [ind,eq]) ?_
    refine Go.sel ?_ (even eq _)
    rw [eq]
    trivial
  refine Go.taken h.text rfl rfl (w:=ind (block t%2 ≠ 0)) rfl (by simp [ind,eq]) ?_
  exact Go.sel (by trivial) (odd eq _)

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.acquire
#print axioms Lachesis.Backward.Main.Issuer.release
