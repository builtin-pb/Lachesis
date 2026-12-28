import Kernels.FA4Backward.Main.ComputeStart

/-! # Initial register state of the compute loop

The two strip pointers are loop invariant. Keep the exact two's
complement bit vector of the diagonal distance. The exit comparison
uses a separate negative counter that increases to zero. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000

open Final (group origin)
open FA4Causal (wd)

def r1695 (D : Setup S) (t : S.Thread) : Regs :=
  [(1253,origin D t .k),(1248,origin D t .v)] ++ r1675 D t

theorem s1675 (h : Active D t) :
    Span t 1653 1673 2 2 (r1675 D t) (r1695 D t) 0 [] := by
  intro n m log f done cont
  have tx := h.text
  obtain ⟨a,b,c,d,e,f₀,g,l⟩ := Final.coordinates h
  obtain ⟨v₀,v₁,v₂,v₃,v₄⟩ := Final.origin_eq h (x:=.v) (by decide)
  obtain ⟨k₀,k₁,k₂,k₃,k₄⟩ := Final.origin_eq h (x:=.k) (by decide)
  have skip : AluOp.apply (.setp .lt 32 true) [work D t,1] = 0 := by
    have bounds := h.tiles
    rw [a_lts,signed_nat (by omega),signed_nat (by decide)]
    exact ind_zero (by omega)
  refine Go.alu tx rfl rfl rfl rfl rfl a ?_
  refine Go.alu tx rfl rfl rfl rfl rfl b ?_
  refine Go.alu tx rfl rfl rfl rfl rfl c ?_
  refine Go.alu tx rfl rfl rfl rfl rfl d ?_
  refine Go.alu tx rfl rfl rfl rfl rfl e ?_
  refine Go.alu tx rfl rfl rfl rfl rfl f₀ ?_
  refine Go.alu tx rfl rfl rfl rfl rfl g ?_
  refine Go.alu tx rfl rfl rfl rfl rfl l ?_
  refine Go.alu tx rfl rfl rfl rfl rfl v₀ ?_
  refine Go.alu tx rfl rfl rfl rfl rfl v₁ ?_
  refine Go.alu tx rfl rfl rfl rfl rfl v₂ ?_
  refine Go.alu tx rfl rfl rfl rfl rfl v₃ ?_
  refine Go.alu tx rfl rfl rfl rfl rfl v₄ ?_
  refine Go.alu tx rfl rfl rfl rfl rfl k₀ ?_
  refine Go.alu tx rfl rfl rfl rfl rfl k₁ ?_
  refine Go.alu tx rfl rfl rfl rfl rfl k₂ ?_
  refine Go.alu tx rfl rfl rfl rfl rfl k₃ ?_
  refine Go.alu tx rfl rfl rfl rfl rfl k₄ ?_
  refine Go.alu tx rfl rfl rfl rfl rfl skip ?_
  refine Go.past tx rfl rfl (w:=0) rfl rfl ?_
  exact Go.sel (b':=r1695 D t) (by trivial) (cont _)

def peer (t : S.Thread) := (1-block t%2)*PTX.ctaSharedWindow + 1024 + 344

private theorem mapPeer (h : Active D t) {b : Regs}
    (ha : b.lookup 75 = some (base t+344)) (hr : b.lookup 1209 = some (1-block t%2))
    (cont : (script t done).Walk t (round 2) n 1686 m ((1267,peer t)::b) f log) :
    (script t done).Walk t (round 2) (n+1) 1685 m b f log := by
  let i : Instr Reg := .mapa 1267 (.reg 75) (.reg 1209)
  have step (s : State) (hs : At (round 2) s 1685 m b) (u : Told) (v : Pick) :
      Instr.step (S.prog.env t) s u v i =
        some (⟨[],[]⟩,(s.set 1267 (peer t)).adv) := by
    simp only [i,Instr.step,TState.val,hs.kn ha,hs.kn hr,Option.bind_eq_bind,Option.bind_some,
      h.mapa (by omega : 1-block t%2 < 2) (by decide : 344 < 231424)]
    rfl
  refine Go.silent (pc':=1686) (i:=i) h.text rfl rfl (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,eq⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans eq))
  exact ⟨rfl,_,(hs.set _ _).next,cont⟩

def r1708 (D : Setup S) (t : S.Thread) : Regs :=
  [(1267,peer t),(1266,1024+88),(1265,1024+72),(1264,wd ((D.c.keys : ℤ)-key D t)),
   (1263,key D t),(1260,1024+96)] ++ r1695 D t

theorem s1695 (h : Active D t) :
    Span t 1673 1686 2 2 (r1695 D t) (r1708 D t) 0 [] := by
  intro n m log f done cont
  have tx := h.text
  have hp : pairX D t < D.c.pairs := (D.main_bounds t h.launch).2.1
  have rank : block t%2 = AluOp.apply (.and 32) [2*pairX D t+block t%2,1] := by
    rw [a_low (k:=1) (y:=1) rfl (by decide)]; omega
  obtain ⟨_,_,_,_,row,_,_,left⟩ := Main.coordinates D.inv.sizes hp
    (Nat.mod_lt (block t) Nat.two_pos) (tid:=tid t) rank
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  iterate 5 refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine h.map_zero rfl rfl (p:=96) rfl (by decide) ?_
  iterate 3 refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl left ?_
  refine h.map_zero rfl rfl (p:=72) rfl (by decide) ?_
  refine h.map_zero rfl rfl (p:=88) rfl (by decide) ?_
  refine mapPeer h rfl rfl ?_
  rw [row]
  exact Go.sel (b':=r1708 D t) (by trivial) (cont _)

/-- The counters at loop head, i completed iterations. -/
def frame (D : Setup S) (t : S.Thread) (i : Nat) : Regs :=
  let a := firstTile D t+i
  [(1282,i),(1281,i%2),(1280,i%2),(1279,0x3e0293ee),(1278,i%2),(1277,if i=0 then 1 else i%2),
   (1276,wd (distance D.c a (key D t) (group t))),(1270,128*a),
   (1269,wd ((a : ℤ)-D.c.tiles)),(1267,peer t),(1266,1024+88),(1265,1024+72),
   (1264,wd ((D.c.keys : ℤ)-key D t)),(1260,1024+96),(1253,origin D t .k),
   (1248,origin D t .v),(1235,256*pairX D t+256),(1207,block t%2),
   (1205,groupBase t 214528),(1204,groupBase t 214016),(97,base t+328),(75,base t+344),(38,warp t),(32,base t),
   (8,D.c.keys),(7,D.c.queries),(0,tid t)]

def frameKeys :=
  [1282,1281,1280,1279,1278,1277,1276,1270,1269,1267,1266,1265,1264,1260,1253,1248,
   1235,1207,1205,1204,97,75,38,32,8,7,0]

theorem s1708 (h : Active D t) :
    Span t 1686 1701 2 2 (r1708 D t) (frame D t 0) 0 [] := by
  intro n m log f done cont
  have tx := h.text
  have ht : firstTile D t < D.c.tiles :=
    Strips.has_work D.inv.sizes (D.main_bounds _ h.launch).2.1
  obtain ⟨count,tile,dist⟩ := initial D.inv.sizes ht (key_bounds h).1 (group_bound t)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  iterate 9 refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  rw [dist,tile,count]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Entry.scale D h.launch (accepts (script t done) t) ?_
  iterate 3 refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  exact Go.sel (b':=frame D t 0) (by trivial) (cont _)

theorem enter (h : Active D t) :
    Span t 1614 1701 2 2 (Init.ready D t) (frame D t 0) 3 (before t) := by
  intro n m log f done cont
  refine Span.run (n:=n+70) (s1636 h) ?_
  intro _
  refine Span.run (n:=n+48) (s1653 h) ?_
  intro _
  refine Span.run (n:=n+28) (s1675 h) ?_
  intro _
  refine Span.run (n:=n+15) (s1695 h) ?_
  intro _
  exact s1708 h cont

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.enter
