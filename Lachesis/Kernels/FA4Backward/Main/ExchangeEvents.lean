import Kernels.FA4Backward.Main.ExchangeIndices
import Kernels.FA4Backward.Main.LoadReadSpill
import Kernels.FA4Backward.Main.LoadReadBody

/-! # The actual write, read and transfer events for exchanged dS -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

open FA4Causal (spot)
open Load
variable {g s h : Nat} {act : Act} {v' : Val} {rec : Record}

def putAt (D : Setup S) (t : S.Thread) (i g k : Nat) :=
  (statBook D t).baseAt i + (start D t i g+k)

def address (t : S.Thread) (g k : Nat) := Compute.offset t (origin t g) k

structure Put (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (i g k : Nat) (e : H.E) : Prop where
  active : Active D t
  role : 4 ≤ warp t ∧ warp t < 12
  turn : i < work D t
  half : g < 2
  vec : k < 4
  own : ∃ a v, H.X.ev e = .own t (t,pos t (putAt D t i g k)) 0
    (.acc ⟨sharedBytes (block t) a 4,.write .weak v⟩)
  record : ∃ ws : {ws : List Nat // ws.length = 4},
    (H.runs t)[pos t (putAt D t i g k)]? =
      some (Reduce.spill t (address t g k) ws.val)

theorem posted (ht : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (hg : g < 2) (hk : k < 4)
    (hs : shape t (.store4 t (address t g k)) m rec)
    (hr : (H.runs t)[pos t (putAt D t i g k)]? = some rec)
    (here : AtIssue H t (pos t (putAt D t i g k)) e) :
    Put D H pos t i g k e := by
  obtain ⟨u,rfl⟩ := hs.1
  refine ⟨ht,hw,hi,hg,hk,?_,u,hr⟩
  obtain ⟨r,j,x,hx,own⟩ := here.direct hr rfl
  rcases r with _|r
  · simp only [Reduce.spill,AllReduce.writeVec,List.getElem?_cons_zero,Option.bind_some] at hx
    obtain ⟨⟨fp,v⟩,hv,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hx)
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.of_mem_zip hv).1
    exact ⟨_,_,own⟩
  simp [Reduce.spill,AllReduce.writeVec] at hx

structure Move (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (i : Nat) (o r w a : H.E) : Prop where
  active : Active D t
  role : 4 ≤ warp t ∧ warp t < 12
  turn : i < work D t
  tx : tid t%256 = 0
  issued : H.X.ev o = .own t (t,pos t (Pulse.sendAt D t 344 i 2)) 0 (.issue .bulkMb)
  rd : ∃ v, H.X.ev r = .unit o ⟨sharedBytes (block t) 132096 16384,.read .weak (.feed .src) v⟩
  cp : H.X.ev w = .unit o ⟨sharedBytes (Issuer.other t) (Compute.landing t) 16384,.copy r⟩
  sig : ∃ v, H.X.ev a = .unit o (.signal (sharedBytes (Issuer.other t) 344 8) (.mb 0 (-16384)) v)
  only : ∀ y x, H.X.ev y = .own t (t,pos t (Pulse.sendAt D t 344 i 2)) 0 x → y = o
  cover : ∀ y b, H.X.ev y = .unit o b → y = r ∨ y = w ∨ y = a

variable {rd : H.E}

theorem moved (all : S.prog.Executes H.runs H.X) (ht : Active D t)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) (tx : tid t%256 = 0)
    (hs : shape t (Compute.copy t) m rec)
    (hr : (H.runs t)[pos t (Pulse.sendAt D t 344 i 2)]? = some rec) :
    ∃ o r w a, Move D H pos t i o r w a := by
  obtain ⟨u,rfl⟩ := hs.1
  obtain ⟨o,r,w,a,_,own,read,copy,sig,_,only,cover⟩ := tile_events all hr
  refine ⟨o,r,w,a,ht,hw,hi,tx,own,⟨_,read⟩,copy,⟨_,sig⟩,only,?_⟩
  intro y b hb
  simpa using cover y b hb

theorem Move.unique (m : Move D H pos t i o rd w a)
    {o' rd' w' a' : H.E} (z : Move D H pos t i o' rd' w' a') :
    rd' = rd ∧ w' = w := by
  obtain rfl := m.only _ _ z.issued
  obtain ⟨_,rr⟩ := z.rd
  obtain ⟨_,sig⟩ := m.sig
  obtain ⟨_,read⟩ := m.rd
  constructor
  · rcases m.cover _ _ rr with same|rfl|rfl
    · exact same
    · rw [m.cp] at rr; have no := congrArg Lachesis.Access.op (Event.unit.inj rr).2; cases no
    rw [sig] at rr; have no := congrArg Lachesis.Access.op (Event.unit.inj rr).2; cases no
  have cp := z.cp
  rcases m.cover _ _ cp with rfl|same|rfl
  · rw [read] at cp; have no := congrArg Lachesis.Access.op (Event.unit.inj cp).2; cases no
  · exact same
  rw [sig] at cp; have no := congrArg Lachesis.Access.op (Event.unit.inj cp).2; cases no

theorem Move.hit (x : Move D H pos t i o rd w a) (low : 1024 ≤ p)
    (hr : (H.runs t)[pos t (Pulse.sendAt D t 344 i 2)]? = some rec)
    (hs : shape t (Compute.copy t) m rec)
    (here : AtIssue H t (pos t (Pulse.sendAt D t 344 i 2)) e)
    (loc : H.X.In e (some 1,sm c p)) : e = rd ∨ e = w := by
  obtain ⟨u,rfl⟩ := hs.1
  rcases here.raw hr with ⟨s,m,y,hit,own⟩ | ⟨o',b,m,y,z,op,hb,own,_,unit,_⟩
  · cases s <;> cases m <;> simp [Compute.copyRecord,tileRec] at hit
    subst y
    rw [In,fp_own own] at loc
    cases loc
  have hx : b = 0 := by
    cases b
    · rfl
    simp [Compute.copyRecord,tileRec] at hb
  subst b
  have eq := x.only _ _ own
  subst o'
  rcases x.cover e _ unit with hit|hit|hit
  · exact .inl hit
  · exact .inr hit
  obtain ⟨_,sig⟩ := x.sig
  rw [hit,In,fp_unit sig] at loc
  exact (mb_away low (by decide : 344 ≤ 352) (unmap loc)).elim

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.Move.hit
#print axioms Lachesis.Backward.Main.Exchange.Move.unique
