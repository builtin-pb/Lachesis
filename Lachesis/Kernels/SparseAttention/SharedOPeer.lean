import Kernels.SparseAttention.SharedOProgram
import Kernels.SparseAttention.BankUpper
import Kernels.SparseAttention.BankWriters
import Kernels.SparseAttention.SharedPSecure

/-! # A peer access at its pair and four-warp turn -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
  {x y : H.E} {i j c z : Nat} {A : Access Loc Empty .thread}

theorem observed (clock : Bank.Clock H)
    (hp : Soft.PeerByte z) (hw : wp t < 4)
    (event : H.X.ev x = .own t (t,i) 0 (.acc A))
    (weak : Weak A) (hit : H.X.In x (sm c z)) :
    ∃ (R : Rec) (s : Frame), (H.runs t)[i]? = some R ∧
      Named.turn (H.runs t) t.1 (Soft.sync (wp t)) i = s.x ∧
      Named.turn (H.runs t) t.1 .all i = s.y ∧ Scratch t s c z R A := by
  obtain ⟨_,_,eq,h⟩ := H.own event
  cases eq
  obtain ⟨R,hr,h⟩ := Option.bind_eq_some_iff.mp h
  have nz : R ≠ ⟨[],[]⟩ := by rintro rfl; cases h
  obtain ⟨s,_,_,holds,_,rep⟩ := here clock hw (H.past_of event) hr nz
  obtain ⟨st,fst,at_⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨R,s,hr,holds.pair,holds.full,rep.peer A ⟨st,fst,List.mem_of_getElem? at_⟩
    weak c z hp (by simpa [In,Exec.fp,event,Ev.fp] using hit)⟩

theorem fits_cta {a : Soft.Slot} (fits : a.Fits t (sm c z)) : t.1.val = c := by
  generalize eq : sm c z = l at fits
  cases fits <;> exact (sm_eq eq).1.symm

theorem peer_payload (clock : Bank.Clock H) (hp : Soft.PeerByte z) {e : H.E} (ni : ¬H.X.IsInit e)
    (mem : H.X.IsMemOp e) (hit : H.X.In e (sm c z)) : Payload H c e := by
  rcases mem with rd|wr
  · obtain ⟨t,i,fp,v,_,cta,ev⟩ := Bank.slotReader (.inl hp) rd hit
    exact ⟨.read ev,by rw [originCta,ev]; exact (H.graph.own_cta ev).trans cta,
      fun _ => by rw [wv,ev,acc?,ev];rfl,
      fun _ _ => by rw [wv,ev,acc?,ev];rfl⟩
  · obtain ⟨t,i,fp,n,hw,ev⟩ := H.peers z hp c e wr hit ni
    obtain ⟨_,_,_,_,_,touch⟩ := observed clock hp hw ev (.inl ⟨_,rfl⟩) hit
    cases touch with
    | store _ h =>
      obtain ⟨_,fits,_⟩ := h
      exact .write (fits_cta fits) ev

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.peer_payload
