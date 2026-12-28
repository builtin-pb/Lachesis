import Kernels.FA4Backward.Main.PulseSeries
import Kernels.FA4Backward.Main.LoadReadTag

/-! # Correspondence of the internal messages with action lists -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

inductive Label (D : Setup S) (t : S.Thread) : Nat → Act → Prop where
  | once {p n : Nat} (port : p ∈ [112,120,296,328]) : Label D t n (poll t p 1)
  | test {p m : Nat} {f : Nat → Nat} (port : p ∈ offsets) (valid : Series D t p f m) :
      Label D t (f m) (poll t p m)
  | post {c p i k : Nat} {tx : Nat} {wr : Wr} {sc : Scope} (s : Ticket D t p c i k)
      (loc : stamp p c k = .localRmw) (upd : (Word.internal p).upd k = .mb 1 tx)
      (scope : (sc = .cta ∧ block t = c) ∨ sc = .cluster) :
      Label D t (sendAt D t p i k) (.signal (sharedBytes c p 8) sc wr tx)
  | exchange {i : Nat} (s : Ticket D t 344 (Issuer.other t) i 2) :
      Label D t (sendAt D t 344 i 2) (Compute.copy t)
  | commit {p i : Nat} (s : ∀ r < 2, Ticket D t p (block t+r) i 0)
      (dest : p ∈ [64,80,112,120,144,336]) (even : block t%2 = 0) :
      Label D t (sendAt D t p i 0) (.commitBoth t p)

abbrev Labeled (D : Setup S) (t : S.Thread) :=
  Tagged offsets t (Label D t)

variable {f : Nat → Nat}

theorem Series.label (v : Series D t p f m) (hp : p ∈ offsets)
    (loc : n = f m) (arg : Phase.odd .parity i = (m%2 == 0)) :
    Label D t n (Issuer.waitAt t p i) := by
  rw [loc,Issuer.waitAt,arg]
  exact .test hp v

theorem Series.checked (v : Series D t p f m) (hp : p ∈ offsets)
    (lt : f m < n) : Checked D t n p m := ⟨f,hp,v,lt⟩

theorem relay_exact (D : Setup S) (hw : warp t = 14) :
    (relayBook D t).Exact (Main.actions D t) := by
  refine ⟨[fixed Script.exitRecord],?_⟩
  simp only [Main.actions,role,hw,show ¬14<4 by decide,show ¬14<12 by decide,
    show ¬(14:Nat)=12 by decide,show ¬(14:Nat)=13 by decide,↓reduceIte,relayBook,
    Book.page,lead,Relay.program,Relay.actions,List.append_assoc,List.cons_append,List.nil_append]

theorem reduce_exact (D : Setup S) (hw : warp t < 4) :
    (reduceBook D t).Exact (Main.actions D t) := by
  refine ⟨Reduce.trailer t,?_⟩
  simp only [Main.actions,role,ite_eq_left hw,reduceBook,Book.page,lead,Reduce.program,
    Reduce.iterations,List.append_assoc,List.cons_append,List.nil_append]

theorem leading {b : Book} (exact_ : b.Exact (Main.actions D t))
    (lim : i < b.count) (start : ∀ j, j < b.count →
      (b.turn j)[0]? = some (poll t p (j+1))) :
    Series D t p (fun m => b.baseAt (m-1)) (i+1) := by
  refine series (turn:=fun j => j-1) (slot:=fun _ => 0) exact_ ?_ ?_
  · intro j hj lo
    have e : j-1+1 = j := by omega
    exact ⟨by omega,by simpa only [e] using start (j-1) (by omega)⟩
  intros
  omega

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.leading
