import Kernels.SpeculativeTree.WalkTrace
import Kernels.SpeculativeTree.WalkInitial
import Kernels.SpeculativeTree.Observed

/-! # Completed and partial walks in an admitted history -/
namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {t : S.Thread} {x : Batch} {r : Record}

theorem WalkEvent.clean (h : WalkEvent x t r) : r.fails = false := by
  cases h with
  | input h =>
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
    rfl
  | _ => rfl

variable (H : History S programs n calls) {e : H.E}

theorem walk_exits (ht : t.1.val%3 = 0) : H.Exits t := by
  refine ⟨Initial (S:=S) (calls (t.1.val/3)) t,fun P => ⟨P.walk_exact ht,?_⟩⟩
  obtain ⟨j,rs,_,path,ex,good,_⟩ := H.events ht (T:=P.toTrack) P.start
  exact P.finishes path ex (fun r h => (good _ r h).clean)

theorem walk_length (ht : t.1.val%3 = 0) (present : H.Present t) :
    (H.runs t).length ≤ 2^23 := by
  obtain ⟨P⟩ := H.of_issued t (Initial (S:=S) (calls (t.1.val/3)) t)
  obtain ⟨j,rs,cap,path,_⟩ := H.events ht (T:=P.toTrack) P.start
  rw [← (P.walk_exact ht).whole present]
  exact (P.upper path).trans cap

theorem walk_seen (ht : t.1.val%3 = 0) {q k y}
    (he : H.X.ev e = .own t q k y) :
    ∃ i r, q = (t,i) ∧ WalkEvent (calls (t.1.val/3)) t r ∧ AllReduce.Record.Has r k y := by
  obtain ⟨i,_,rfl,_⟩ := H.own he
  obtain ⟨P⟩ := H.of_issued t (Initial (S:=S) (calls (t.1.val/3)) t)
  obtain ⟨j,rs,_,path,_,good,_⟩ := H.events ht (T:=P.toTrack) P.start
  obtain ⟨mem,hit⟩ := P.observed (P.walk_exact ht) he path
  exact ⟨i,_,rfl,good _ _ mem,hit⟩

def Stored (e : H.E) (t : S.Thread) (j : Nat) (a : Tensor) (i v : Nat) : Prop :=
  H.X.ev e = .own t (t,j) 0 (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
    (calls (t.1.val/3)) t a (a.width*i) a.width,.write .weak v⟩)

theorem walk_stored (ht : t.1.val%3 = 0) {q k ls op}
    (he : H.X.ev e = .own t q k (.acc ⟨ls,op⟩)) (hw : op.writes) :
    let x := calls (t.1.val/3)
    request t < x.size ∧ ∃ j a i v, (a,i,v) ∈ walkWrites x (request t) ∧ H.Stored e t j a i v := by
  obtain ⟨j,r,rfl,ev,d,hit⟩ := H.walk_seen ht he
  cases ev with
  | input h =>
    obtain ⟨a,_,i,_,v,_,_,rfl⟩ := h
    cases k <;> cases d <;> simp [wordRead] at hit
    obtain ⟨rfl,rfl⟩ := hit
    contradiction
  | store hb hv =>
    cases k <;> cases d <;> simp [wordWrite] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨hb,j,_,_,_,hv,he⟩
  | arg =>
    cases k <;> cases d <;> simp [argumentRead] at hit
    obtain ⟨rfl,rfl⟩ := hit
    contradiction
  | _ => cases k <;> cases d <;> simp [startWait] at hit

theorem walk_issued (ht : t.1.val%3 = 0) {q k}
    (he : H.X.ev e = .own t q k .exit)
    (hb : request t < (calls (t.1.val/3)).size) {a i v}
    (hw : (a,i,v) ∈ walkWrites (calls (t.1.val/3)) (request t)) :
    ∃ f j, H.Stored f t j a i v := by
  obtain ⟨z,run⟩ := H.issued.1 t
  obtain ⟨P,post⟩ := H.prefix_at t (Initial (S:=S) (calls (t.1.val/3)) t) run
  obtain ⟨l,rs,_,path,_,_,emit⟩ := H.events ht (T:=P.toTrack) P.start
  obtain ⟨present,ex⟩ := H.exit_last he
  rw [show (H.runs t).drop P.cut = [] by rw [(P.walk_exact ht).whole present,List.drop_length]] at post
  obtain rfl : z = P.state P.cut := post
  have exited := ex run
  have end_le : l ≤ P.cut := le_of_not_gt fun lt =>
    (path.path.at_step (Nat.zero_le _) lt).1 exited
  obtain ⟨j,hj⟩ := emit hb _ _ _ hw
  obtain ⟨_,lt,eq⟩ := path.path.record hj
  obtain ⟨f,hf⟩ := present (i:=j) (k:=0) (j:=0)
    (x:=.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ (calls (t.1.val/3)) t a
      (a.width*i) a.width,.write .weak v⟩) (by rw [ownAt,P.agree j (lt.trans_le end_le),eq]; rfl)
  exact ⟨f,j,hf⟩

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.walk_issued
