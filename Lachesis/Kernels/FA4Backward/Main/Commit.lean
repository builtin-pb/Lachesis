import Kernels.FA4Backward.Main.Peer
import Kernels.FA4Backward.Main.Span

/-! # Multicast completion of paired multiplies

Mask three issues two completion units in rank order. Each unit adds
a single arrival, with no pending byte adjustment. The two completions
have distinct records of the values they read. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread} {pc p m n : Nat}
    {f : List Act} {K : State → Prop} {b : Regs} {done : List Record → Prop} {log : List Record}

def reported (t : S.Thread) (p : Nat) (u : Told) : Record :=
  ⟨[[.issue .commit,.issue .commit]],[[.signal (sharedBytes (block t) p 8)
    (.mb 1 0) (u.unit 0 0)],[.signal (sharedBytes (block t + 1) p 8) (.mb 1 0) (u.unit 1 0)]]⟩

def Act.commitBoth (t : S.Thread) (p : Nat) : Act := .localStep fun r => ∃ u, r = reported t p u

theorem Active.commit (h : Active D t) (he : block t%2 = 0) {a mask : Src Reg}
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.commit a (some mask)))
    (ha : opd (block t%2*PTX.ctaSharedWindow) b a = some (base t+p))
    (hm : opd (block t%2*PTX.ctaSharedWindow) b mask = some 3)
    (room : p+8 ≤ 231424) (al : p%8 = 0)
    (cont : ∀ u, (script t done).Walk t K n (pc+1) m b f (reported t p u::log)) :
    (script t done).Walk t K (n+1) pc m b (.commitBoth t p::f) log := by
  have step (s : State) (hs : At K s pc m b) (u : Told) (v : Pick) :
      Instr.step (S.prog.env t) s u v (.commit a (some mask)) = some (reported t p u,s.adv) := by
    have small := show p < 231424 by omega
    have a0 := h.mapa (by decide : 0 < 2) small
    have a1 := h.mapa (by decide : 1 < 2) small
    have b0 := h.cluster_mbar (by decide : 0 < 2) room al
    have b1 := h.cluster_mbar (by decide : 1 < 2) room al
    rw [he,Nat.sub_zero,Nat.add_zero] at b0
    rw [he,Nat.sub_zero] at b1
    simp only [Instr.step,hs.kn.opd h.text ha,Option.mapM,hs.kn.opd h.text hm,
      show (some <$> some (3 : Nat)) = some (some 3) from rfl,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def,Env.dests,
      show (List.range (Nat.log2 3+1)).filter (Nat.testBit 3) = [0,1] from rfl,
      List.map_cons,List.map_nil,ne_eq,List.cons_ne_nil,not_false_eq_true,guard,↓reduceIte,
      List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil,h.cluster_here small (Nat.mod_one _) rfl,Option.isSome_some,
      a0,a1,b0,b1]
    rfl
  refine Script.record h.text hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,did⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans did))
  refine ⟨⟨⟨u,rfl⟩,?_⟩,fun _ => ⟨rfl,b,K,hs.next,cont u⟩⟩
  intro l o ins met
  obtain ⟨st,hst,he⟩ := met.mem
  obtain rfl := List.mem_singleton.mp hst
  simp at he

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Active.commit
