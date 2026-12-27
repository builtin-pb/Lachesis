import Kernels.SparseAttention.SharedPayload
import Kernels.SparseAttention.SharedPRank

/-! # Shared P payload safety -/

namespace Lachesis.SparseAttention.Memory
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c z : Nat} {x : H.E}
    {i n : Nat} {fp : List Loc} {t : Thread k} {done : Prop}

theorem Payload.write (cta : t.1.val = c)
    (e : H.X.ev x = .own t (t,i) 0 (.acc ⟨fp,.write .weak n⟩)) : Payload H c x where
  data := .write e
  origin := by rw [originCta,e]; exact (H.graph.own_cta e).trans cta
  ordinary _ := by rw [wv,e,acc?,e];rfl
  free _ _ := by rw [wv,e,acc?,e];rfl

theorem Payload.read {e : H.E} {op : AsyncOp} {v : Val} (cta : t.1.val = c)
    (head : H.X.ev e = .own t (t,i) 0 (.issue op))
    (read : H.X.ev x = .unit e ⟨fp,.read .weak (.feed .src) v⟩) : Payload H c x where
  data := .unit_read read
  origin := by rw [originCta,read]; exact (H.graph.own_cta head).trans cta
  ordinary _ := by rw [wv,read,acc?,read];rfl
  free _ _ := by rw [wv,read,acc?,read];rfl

theorem Publication.payload (O : Order H) (lo : 221184 ≤ z) (hi : z < 229376)
    {e : H.E} (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e) (hit : H.X.In e (sm c z)) : Payload H c e := by
  obtain ⟨_,use⟩ := Publication.cover O.clock lo hi mem hit ni
  cases use with
  | write w =>
    obtain ⟨_,_,ew⟩ := w.word.event
    exact .write w.word.cta ew
  | load r =>
    obtain ⟨_,_,_,head,read,_⟩ := r.source.event
    exact .read r.cta head read

theorem Publication.secure (O : Order H) (lo : 221184 ≤ z) (hi : z < 229376) :
    Secure H (sm c z) done :=
  sharedSecure (Publication.safe O c z lo hi) (Publication.payload O lo hi)

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Publication.secure
