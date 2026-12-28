import Kernels.FA4Backward.Main.Peer
import Kernels.FA4Backward.Main.Interval
import Kernels.FA4Backward.Main.Span

/-! # Common bounds of the specialized warps

The unit of progress of all four roles is a packed query tile.
The first such tile depends on the pair coordinate, not the rank.
Only an address within a tile uses the latter. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {pc n m d p : Nat} {K : State → Prop} {b : Regs}
  {f : List Act} {done : List Record → Prop} {log : List Record}

def pairX (D : Setup S) (t : S.Thread) := block t % (2*D.c.pairs) / 2
def firstTile (D : Setup S) (t : S.Thread) := firstQuery D.c (256*pairX D t) / 32
def work (D : Setup S) (t : S.Thread) := D.c.tiles - firstTile D t

theorem Active.tiles (h : Active D t) :
    0 < work D t ∧ work D t < 2^17 := by
  have bound := (Layout.widths D.inv.sizes).2.2.2.1
  have first : firstTile D t < D.c.tiles :=
    Strips.has_work D.inv.sizes (D.main_bounds _ h.launch).2.1
  unfold work
  omega

theorem work_eq (D : Setup S) (e : block t = block u) : work D t = work D u := by
  unfold work firstTile pairX
  rw [e]

def Issuer.rank (t : S.Thread) := 1 - block t%2

def Issuer.other (t : S.Thread) := block t - block t%2 + Issuer.rank t

theorem Active.map_rank (h : Active D t) {a x : Src Reg} {r : Nat}
    (hp : Nat.blt pc 3164 = true) (hc : backward.line pc = (none,.mapa d a x))
    (ha : opd (block t%2*PTX.ctaSharedWindow) b a = some (base t+p)) (hx : opd (block t%2*PTX.ctaSharedWindow) b x = some r)
    (hr : r < 2) (room : p < 231424)
    (cont : (script t done).Walk t K n (pc+1) m ((d,r*PTX.ctaSharedWindow+1024+p)::b) f log) :
    (script t done).Walk t K (n+1) pc m b f log := by
  have step (s : State) (hs : At K s pc m b) (u : Told) (v : Pick) :
      Instr.step (S.prog.env t) s u v (.mapa d a x) =
        some (⟨[],[]⟩,(s.set d (r*PTX.ctaSharedWindow+1024+p)).adv) := by
    simp only [Instr.step,hs.kn.opd h.text ha,hs.kn.opd h.text hx,
      Option.bind_eq_bind,Option.bind_some,h.mapa hr room]
    rfl
  refine Go.silent (pc':=pc+1) h.text hp hc (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,eq⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans eq))
  exact ⟨rfl,_,(hs.set _ _).next,cont⟩

theorem Active.map_zero (h : Active D t) {a : Src Reg}
    (hp : Nat.blt pc 3164 = true) (hc : backward.line pc = (none,.mapa d a (.imm 0)))
    (ha : opd (block t%2*PTX.ctaSharedWindow) b a = some (base t+p)) (room : p < 231424)
    (cont : (script t done).Walk t K n (pc+1) m ((d,1024+p)::b) f log) :
    (script t done).Walk t K (n+1) pc m b f log := by
  simpa only [Nat.zero_mul, Nat.zero_add] using
    (h.map_rank hp hc ha (r:=0) rfl (by decide) room
      (by simpa only [Nat.zero_mul, Nat.zero_add] using cont))

theorem nextOdd (i : Nat) : AluOp.apply (.xor 32) [i%2,1] = (i+1)%2 := by
  rcases (show i%2=0 ∨ i%2=1 by omega) with e|e <;> rw [e]
  · exact (show (0:Nat) ^^^ 1 = 1 by decide).trans (by omega)
  · exact (show (1:Nat) ^^^ 1 = 0 by decide).trans (by omega)

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Active.tiles
