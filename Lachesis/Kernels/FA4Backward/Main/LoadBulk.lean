import Kernels.FA4Backward.Main.TileSites
import Kernels.FA4Backward.Vector
import Proofs.Kit.StepFacts

/-! # The 512-byte transfers from the two preprocess outputs

The source is a consecutive run of statistics at four heads times
thirty-two queries. Its last word is the fourth head of the last row.
Both CTAs read a copy, each with its own completion barrier. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

variable {x : Buffer} {p r : Nat}

def pack (D : Setup S) (t : S.Thread) := block t / (2*D.c.pairs) % D.c.packs
def batch (D : Setup S) (t : S.Thread) := block t / (2*D.c.pairs*D.c.packs)

def origin (D : Setup S) (t : S.Thread) (x : Buffer) :=
  D.c.base x + (D.c.stride x * pack D t + D.c.plane x * batch D t) * 4

def source (D : Setup S) (t : S.Thread) (x : Buffer) (i : Nat) :=
  origin D t x + 512*i

/-- The same word as in the preprocess, numbered here by its place
in this transfer. -/
theorem word (D : Setup S) (t : S.Thread) (x : Buffer) (i j : Nat) :
    source D t x i + 4*j =
    statistic D.c x (batch D t) (4*pack D t + j%4) (32*i+j/4) := by
  have hq : (4*pack D t + j%4)/4 = pack D t := by omega
  have hr : (4*pack D t + j%4)%4 = j%4 := by omega
  rw [source,origin,statistic,hq,hr,Nat.mul_comm (D.c.stride x),Nat.mul_comm (D.c.plane x)]
  omega

theorem first_lt (h : Active D t) : firstTile D t < D.c.tiles :=
  Strips.has_work D.inv.sizes (D.main_bounds _ h.launch).2.1

theorem grid (h : Active D t) :
    pack D t < D.c.packs ∧ batch D t < D.c.batch :=
  ⟨(D.main_bounds t h.launch).2.2.2.1,(D.main_bounds t h.launch).2.2.2.2.1⟩

theorem inside (h : Active D t) (hx : x = .dot ∨ x = .log₂) (hi : i < D.c.tiles) :
    source D t x i + 512 ≤ D.c.base x + D.c.bytes x ∧
    source D t x i < 2^64 ∧ source D t x i % 16 = 0 := by
  obtain ⟨hp,hb⟩ := grid h
  unfold Call.packs at hp
  have hh : 4*pack D t + 127%4 < D.c.channels .q := by simp only [Call.channels]; omega
  have hq : 32*i + 127/4 < D.c.queries := by unfold Call.tiles at hi; omega
  have bound := (Layout.statistic_range D.inv.sizes hx hb hh hq).2.1
  rw [← word D t x i 127] at bound
  have last := Layout.end_lt ((D.adm.2.1 D.A (by rw [D.ls]; simp)).2.1) D.inv.memory x
  refine ⟨by omega,by omega,?_⟩
  have al := (D.inv.memory.allocated x).2.1
  rcases hx with rfl | rfl <;>
    simp only [source,origin,Call.stride,Call.plane,Call.padded] <;>
    ring_nf <;> omega

theorem readBytes (h : Active D t) (hx : x = .dot ∨ x = .log₂) (hi : i < D.c.tiles) :
    (S.prog.env t).bytes (.sp .global) 16 512 (source D t x i) =
      some (D.localBytes t (source D t x i) 512) := by
  obtain ⟨lim,_,al⟩ := inside h hx hi
  have low : D.c.base x ≤ source D t x i := by unfold source origin; omega
  obtain ⟨_,ls,hb,he⟩ := D.inv.buffer_bytes D.ls D.adm (x:=x)
    (o:=source D t x i - D.c.base x) (n:=512) (by decide) (by omega)
  rw [Nat.add_sub_of_le low] at hb he
  rw [localBytes,hb,Option.getD_some]
  exact he t _ (.inl rfl) 16 al

def record (D : Setup S) (t : S.Thread) (x : Buffer) (i p r : Nat) (u : Told) :=
  tileRec (D.localBytes t (source D t x i) 512) (sharedBytes (block t) p 512)
    (sharedBytes (block t) r 8) [] 512 (u.unit 0 1) (u.unit 0 2)

def bulk (D : Setup S) (t : S.Thread) (x : Buffer) (i p r : Nat) : Act :=
  .localStep fun z => ∃ u, z = record D t x i p r u

variable {dst src mb sz : Src Reg} {b : Regs} {pc d : Nat} {K : State → Prop}

private theorem bulk_step (h : Active D t) (hx : x = .dot ∨ x = .log₂)
    (hi : i < D.c.tiles) (hp : p+512 ≤ 231424) (ha : p%16 = 0)
    (hr : r+8 ≤ 231424) (hb : r%8 = 0)
    {s : State}
    (hd : s.val (S.prog.env t) dst = some (base t+p))
    (hs : s.val (S.prog.env t) src = some (source D t x i))
    (hm : s.val (S.prog.env t) mb = some (base t+r))
    (hk : s.val (S.prog.env t) sz = some 512)
    (u : Told) (v : Pick) :
    Instr.step (S.prog.env t) s u v (.cpBulk .cluster (.sp .global) dst src
      (.bytes sz) (some mb) none false) = some (record D t x i p r u,s.adv) := by
  have dest := h.cluster_bytes (Nat.mod_lt (block t) Nat.two_pos) hp (by decide) ha rfl
  rw [show block t - block t%2 + block t%2 = block t by omega] at dest
  have val : ∀ a ∈ [dst,src,sz,mb], (s.val (S.prog.env t) a).isSome := by
    intro a ha'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha'
    rcases ha' with rfl|rfl|rfl|rfl
    · rw [hd]; rfl
    · rw [hs]; rfl
    · rw [hk]; rfl
    · rw [hm]; rfl
  have step := step_cpBulk_some (dw:=.cluster) (sw:=.sp .global)
    (dst:=dst) (src:=src) (k:=sz) (mb:=mb) (env:=S.prog.env t) (s:=s)
    (ls:=D.localBytes t (source D t x i) 512) (ld:=sharedBytes (block t) p 512)
    (lm:=sharedBytes (block t) r 8) u v (by rw [TState.num_of_val hk]; rfl)
    (by simp) (by rw [TState.num_of_val hs,TState.num_of_val hk]; exact readBytes h hx hi)
    (by rw [TState.num_of_val hd,TState.num_of_val hk]; exact dest)
    (by rw [TState.num_of_val hm]; exact h.mbar_here hr hb) val
  rw [TState.num_of_val hk] at step
  exact step

theorem issue (h : Active D t) (hx : x = .dot ∨ x = .log₂) (hi : i < D.c.tiles)
    (hp : p+512 ≤ 231424) (ha : p%16 = 0) (hr : r+8 ≤ 231424) (hb : r%8 = 0)
    (bound : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.cpBulk .cluster (.sp .global)
      dst src (.bytes sz) (some mb) none false))
    (hd : opd (block t%2*PTX.ctaSharedWindow) b dst = some (base t+p))
    (hs : opd (block t%2*PTX.ctaSharedWindow) b src = some (source D t x i))
    (hm : opd (block t%2*PTX.ctaSharedWindow) b mb = some (base t+r))
    (hk : opd (block t%2*PTX.ctaSharedWindow) b sz = some 512)
    (cont : ∀ u, (script t done).Walk t K n (pc+1) m b f (record D t x i p r u :: log)) :
    (script t done).Walk t K (n+1) pc m b (bulk D t x i p r :: f) log := by
  have key (s : State) (st : At K s pc m b) := bulk_step h hx hi hp ha hr hb
    (st.kn.opd h.text hd) (st.kn.opd h.text hs) (st.kn.opd h.text hm) (st.kn.opd h.text hk)
  refine Script.record h.text bound hc (fun s st => ⟨.all,.all,_,_,key s st _ _⟩) ?_
  rintro s z y st ⟨u,v,eq⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((key s st u v).symm.trans eq))
  refine ⟨⟨⟨u,rfl⟩,?_⟩,fun _ => ⟨rfl,_,_,st.next,cont u⟩⟩
  intro l o ins meet
  obtain ⟨s',hs',mem⟩ := meet.mem
  obtain rfl := List.mem_singleton.mp hs'
  simp at mem

theorem own (h : Active D t) {a z : Src Reg}
    (hp : Nat.blt pc 3164 = true) (hc : backward.line pc = (none,.mapa d a z))
    (ha : opd (block t%2*PTX.ctaSharedWindow) b a = some (base t+p))
    (hz : opd (block t%2*PTX.ctaSharedWindow) b z = some (block t%2))
    (room : p < 231424)
    (cont : (script t done).Walk t K n (pc+1) m ((d,base t+p)::b) f log) :
    (script t done).Walk t K (n+1) pc m b f log := by
  have step (s : State) (hs : At K s pc m b) (u : Told) (v : Pick) :
      Instr.step (S.prog.env t) s u v (.mapa d a z) =
        some (⟨[],[]⟩,(s.set d (base t+p)).adv) := by
    simp only [Instr.step,hs.kn.opd h.text ha,hs.kn.opd h.text hz,
      Option.bind_eq_bind,Option.bind_some,h.mapa (Nat.mod_lt (block t) Nat.two_pos) room]
    rfl
  refine Go.silent (pc':=pc+1) h.text hp hc (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s z v hs ⟨u,w,eq⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u w).symm.trans eq))
  exact ⟨rfl,_,(hs.set _ _).next,cont⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.issue
