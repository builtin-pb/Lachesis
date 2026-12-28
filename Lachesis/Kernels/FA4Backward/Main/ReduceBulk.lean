import Kernels.FA4Backward.Main.Counted
import Kernels.FA4Backward.Bulk
import Kernels.FA4Backward.Accounting

/-! # Draining registers through shared memory to the accumulator

Shared addresses use offsets into the issuing block's dynamic array.
A bulk instruction checks the alignment of its first byte, then the bounds
of the entire source and destination. The destination size is a multiple
of sixteen, with one RMW per four bytes.
-/

namespace Lachesis.Backward.Main
open Front Setup Script Warp Lachesis.Flow
open AllReduce (writeVec)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {S : Launches} {t : S.Thread} {D : Setup S} {pc m n p a k : Nat}
    {K : State → Prop} {b : Regs} {log : List Record} {f : List Act}
    {done : List Record → Prop} {src dst size : Src Reg}
    {xs : List (Src Reg)} {ws : List Nat}

namespace Reduce

def spill (t : S.Thread) (p : Nat) (ws : List Nat) : Record :=
  writeVec ((List.range 4).map fun i => sharedBytes (block t) (p+i*4) 4) .weak 4 ws

def bulk (D : Setup S) (t : S.Thread) (p a k : Nat) (u : Told) :=
  Bulk.record (sharedBytes (block t) p (4*k)) (D.localBytes t a (4*k))
    k Backward.add (u.unit 0 0) (fun j => u.unit 0 (j+1))

def commit : Record := ⟨[[.commitGroup true]],[]⟩
def wait (k : Nat) : Record := ⟨[[.asyncWait (.groupRead k)]],[]⟩

theorem destination {x : Buffer} (lo : D.c.base x ≤ a)
    (hi : a+4*k ≤ D.c.base x+D.c.bytes x) (align : a%16 = 0) (pos : 0 < 4*k) :
    (S.prog.env t).bytes (.sp .global) 16 (4*k) a = some (D.localBytes t a (4*k)) := by
  have eq : D.c.base x+(a-D.c.base x) = a := Nat.add_sub_of_le lo
  obtain ⟨_,ls,hb,he⟩ := D.inv.buffer_bytes D.ls D.adm (x:=x) (o:=a-D.c.base x) pos
    (by omega)
  rw [eq] at hb he
  simp only [localBytes,hb,Option.getD_some]
  exact he t _ (.inl rfl) 16 align

end Reduce

def Act.store4 (t : S.Thread) (p : Nat) : Act :=
  .localStep fun r => ∃ ws : {ws : List Nat // ws.length = 4}, r = Reduce.spill t p ws.val

def Act.cpReduce (D : Setup S) (t : S.Thread) (p a k : Nat) : Act :=
  .localStep fun r => ∃ u, r = Reduce.bulk D t p a k u

private theorem vector_length {W : Nat} (hv : vals W b xs = some ws) : ws.length = xs.length := by
  induction xs generalizing ws with
  | nil => cases hv; rfl
  | cons a xs ih =>
    rw [vals] at hv
    split at hv
    · next _ ns _ hns =>
      cases hv
      exact congrArg Nat.succ (ih hns)
    contradiction

theorem Active.store4 (h : Active D t)
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.st .weak (.sp .shared) 4 src xs))
    (ha : opd (block t%2*PTX.ctaSharedWindow) b src = some (base t+p))
    (hv : vals (block t%2*PTX.ctaSharedWindow) b xs = some ws)
    (len : xs.length = 4) (fit : p+16 ≤ 231424) (align : p%16 = 0)
    (cont : (script t done).Walk t K n (pc+1) m b f (Reduce.spill t p ws::log)) :
    (script t done).Walk t K (n+1) pc m b (.store4 t p::f) log := by
  refine Script.store h.text hp hc ha hv (ls:=((List.range 4).map fun i =>
    sharedBytes (block t) (p+i*4) 4)) ?_ rfl ⟨⟨⟨ws,(vector_length hv).trans len⟩,rfl⟩,?_⟩ cont
  · rw [len]
    exact h.shared_elems fit (by decide) align rfl
  intro l o ins met
  obtain ⟨st,hst,mem⟩ := met.mem
  obtain rfl := List.mem_singleton.mp hst
  simp at mem

theorem Active.cpReduce (h : Active D t) {x : Buffer}
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.cpReduce dst src size Backward.add 4))
    (hd : opd (block t%2*PTX.ctaSharedWindow) b dst = some a)
    (hs : opd (block t%2*PTX.ctaSharedWindow) b src = some (base t+p))
    (hk : opd (block t%2*PTX.ctaSharedWindow) b size = some (4*k))
    (lo : D.c.base x ≤ a) (hi : a+4*k ≤ D.c.base x+D.c.bytes x) (align : a%16 = 0)
    (fit : p+4*k ≤ 231424) (aligned : p%16 = 0)
    (pos : 0 < 4*k) (size16 : 4*k%16 = 0)
    (cont : ∀ u, (script t done).Walk t K n (pc+1) m b f (Reduce.bulk D t p a k u::log)) :
    (script t done).Walk t K (n+1) pc m b (.cpReduce D t p a k::f) log := by
  have step (s : State) (hs' : At K s pc m b) (u : Told) (v : Pick) :
      Instr.step (S.prog.env t) s u v (.cpReduce dst src size Backward.add 4) =
        some (Reduce.bulk D t p a k u,s.adv) :=
    Bulk.step u v (hs'.kn.opd h.text hd) (hs'.kn.opd h.text hs) (hs'.kn.opd h.text hk)
      (by omega) size16 rfl (Reduce.destination lo hi align pos) (h.shared_bytes fit pos aligned rfl)
  refine Script.record h.text hp hc (fun s e => ⟨.all,.all,_,_,step s e _ _⟩) ?_
  rintro s r z e ⟨u,v,did⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s e u v).symm.trans did))
  refine ⟨⟨⟨u,rfl⟩,?_⟩,fun _ => ⟨rfl,_,_,e.next,cont u⟩⟩
  intro l o ins met
  obtain ⟨st,hst,mem⟩ := met.mem
  obtain rfl := List.mem_singleton.mp hst
  simp at mem

theorem Active.groupCommit (h : Active D t)
    (hp : Nat.blt pc 3164 = true) (hc : backward.line pc = (none,.groupCommit true))
    (cont : (script t done).Walk t K n (pc+1) m b f (Reduce.commit::log)) :
    (script t done).Walk t K (n+1) pc m b (fixed Reduce.commit::f) log :=
  fixed_step h hp hc (fun _ _ _ _ => rfl) (by simp [Simple,Reduce.commit]) cont

theorem Active.groupRead (h : Active D t)
    (hp : Nat.blt pc 3164 = true) (hc : backward.line pc = (none,.asyncWait (.groupRead k)))
    (cont : (script t done).Walk t K n (pc+1) m b f (Reduce.wait k::log)) :
    (script t done).Walk t K (n+1) pc m b (fixed (Reduce.wait k)::f) log :=
  fixed_step h hp hc (fun _ _ _ _ => rfl) (by simp [Simple,Reduce.wait]) cont

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Active.cpReduce
