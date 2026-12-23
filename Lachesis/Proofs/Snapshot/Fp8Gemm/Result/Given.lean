import Proofs.Snapshot.Fp8Gemm.Result.Coverage
import Proofs.Snapshot.Fp8Gemm.Result.Target

/-! # A thread was handed the tile it works on

It started in the tile's cluster, or it had read, before the visit, the whole response of a request that named it. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Reader Output

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Cells.Full v win) {t : Thread ℓ} {i k p C st : Nat} {s : E}

include F in
theorem given {d : Client} (role : View.assigned t d) (at_ : Cells.Event v t p i k) (works : Works v t C i) {x : Ev Loc}
    (ev : G.ev s = .own t (t,k) st x) : Given G s C := by
  cases works with
  | own eq =>
    left
    have ⟨_,_,_,_,_,_,clu,_⟩ := v.index.part.events
    rw [Exec.cluOf,v.index.part.events.own_cta ev,clu]
    exact eq.symm
  | @given n lt ans =>
    right
    obtain ⟨z,hz⟩ := place_covers h (u := t.1) (t := t) rfl
    have mem : z ∈ readers := reader_iff.mpr (by
      unfold View.assigned at role
      rw [← hz,place_job] at role
      rw [role]; nofun)
    have live := at_.live
    have low := at_.visit.lo
    have span := (v.answer_span t role lt.le ((v.lower t (n+1)).trans (low.trans live.le))).2
    have early : (v.book t).read n < k := by unfold Journal.ack Journal.release at span; unfold Journal.read; omega
    have hi : n ≤ (v.book (place h t.1 z)).last := by rw [hz]; exact lt.le
    have small : (v.book (place h t.1 z)).read n < (runs (place h t.1 z)).length := by rw [hz]; omega
    have row := List.getElem?_eq_getElem small
    obtain ⟨y,_,shape⟩ := CLC.load_row v t.1 mem hi row
    rw [shape] at row
    obtain ⟨r,pos⟩ := F.total (.own (place h t.1 z) ((v.book (place h t.1 z)).read n) 0 0) (by rw [Prog.evAt,ownAt,row]; rfl)
    have reading : CLC.reading v t.1 z n r := ⟨mem,hi,pos⟩
    have offer := CLC.seen v t.1 F.sch reading
    rw [← CLC.turn_index n] at reading
    obtain ⟨w,dep,rf⟩ := CLC.source v t.1 reading
    obtain ⟨_,packet⟩ := CLC.packet_of_deposit v t.1 dep
    obtain ⟨f,q,_,offer',_,issue,write,_⟩ := packet.issued
    rw [CLC.turn_index] at offer'
    obtain rfl := CLC.unambiguous v t.1 offer offer'
    obtain ⟨val,_,evr⟩ := CLC.load_event v t.1 reading
    simp only [CLC.turn_index,hz] at evr
    simp only [hz] at issue write
    refine ⟨r,w,f,(v.book t).raw n,⟨_,_,_,_,evr⟩,.inl (v.index.part.events.order evr ev (.inl early)),?_,rf,
      ⟨by rw [Exec.issueOf,write],?_⟩,by simp [Exec.Reads,Exec.acc?,write,Op.reads],?_⟩
    · rw [Exec.Reads,Exec.acc?,evr]; rfl
    · rw [Exec.asyncOp,issue]
    have ⟨_,_,_,_,_,_,_,_,_,answer⟩ := v.index.part.events
    rw [answer]
    exact ans

end Lachesis.Gemm.Result
