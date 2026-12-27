import Kernels.MoeDispatch.Exchange.Readers
import Kernels.MoeDispatch.Sanitize.Plan

/-! # Bank indices used by the actual count accesses

The step after a phase load can use the selected bank only if that load
is already in the admitted graph. This includes unfinished grids. -/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    {t : S.Thread} {allow : Record → Prop} {Q : H.Prefix t allow}
    {r j u i k : Nat} {y : Ev Location} {e : H.E}

theorem read_word {v : Told} {a : Nat} {sem : Strength Rd}
    (read : Q.recd a = readVec (heapVec t.1.val r 0 4 1) sem v) :
    (Q.recd a).own[0]? = some [.acc ⟨heapBytes t.1.val r 0 4,.read sem .ret (v.own 0)⟩] := by
  rw [read]
  rfl

theorem Clock.reply_before (K : Clock H) {a g : Nat} {v : Told}
    (hr : r < 8) (idx : t.1.val = launch j 1 r ∨ t.1.val = launch j 2 r)
    (pa : Q.Aligned) (ev : H.X.ev e = .own t (t,i) k y)
    (grid : Q.recd g = ⟨[[.asyncWait .grid]],[]⟩) (ga : g < a)
    (read : Q.recd a = readVec (heapVec t.1.val r 0 4 1) .weak v)
    (ai : a < i) (pick : Pick) : reply v pick 0 = tag C.before (2*j) := by
  obtain ⟨b,hb,_⟩ := previous pa ev ai (read_word read)
  have value := K.phase (i:=2*j) hr (by rw [dispatch,show (2*j)/2 = j by omega]; omega) hb (past pa hb ga grid)
  rw [reply,value,Val.loaded]
  exact Nat.mod_eq_of_lt (tag_lt _ _)

theorem odd_bank (n j : Nat) : bank (tag n (2*j)) = (n+j)%2 := by
  rw [tag,show 2*n+2*j+1 = 2*(n+j)+1 by omega,bank_odd]

variable {P : H.Prefix t (fun _ => True)}

theorem prepare_bank (traces : Updates H) (cov : TickCoverage H)
    (plans : Prepares H) (hr : r < 8) (idx : t.1.val = launch j 0 r)
    (pa : P.Aligned) (p : Prepare.Plan P r u)
    (he : H.X.ev e = .own t (t,i) k y)
    (lt : Prepare.joinAt (entry t.1.val) u+8 < i) :
    1-bank (p.phase.get 0) = (C.before+j+1)%2 := by
  have read : P.recd (Prepare.joinAt (entry t.1.val) u+8) =
      readVec (heapVec t.1.val r 0 4 1) .weak p.phase.told := by
    apply fun hm => (p.walk.path.record hm).2.2
    simp [Prepare.actions,Prepare.clear]
  obtain ⟨a,ha,_⟩ := previous pa he lt (read_word read)
  have value := prepare_phase traces cov plans hr idx pa p ha (by omega)
  rw [AllReduce.VectorRead.get,reply,value,Val.loaded,Nat.mod_eq_of_lt (tag_lt _ _),odd_bank]
  omega

theorem sanitize_bank (K : Clock H) {m row}
    (hr : r < 8) (idx : t.1.val = launch j 2 r) (live : row < 8*m)
    (pa : P.Aligned) (p : Sanitize.Plan P r m row)
    (he : H.X.ev e = .own t (t,i) k y) (lt : entry t.1.val+22 < i) :
    bank (p.phase.get 0) = (C.before+j)%2 := by
  rw [AllReduce.VectorRead.get,K.reply_before (g:=entry t.1.val+20) hr (.inr idx) pa he
    (by apply fun hm => (p.walk.path.record hm).2.2; simp [Sanitize.actions,live,Sanitize.test,Site.sanitizeGrid])
    (by omega) (by apply fun hm => (p.walk.path.record hm).2.2; simp [Sanitize.actions,live,Sanitize.test]) lt,
    odd_bank]

theorem staged_bank (K : Clock H) {m x d}
    (hr : r < 8) (idx : t.1.val = launch j 4 r)
    (pa : P.Aligned) (p : Stage.Plan P r m x u d)
    (he : H.X.ev e = .own t (t,i) k y) (lt : entry t.1.val+15 < i) :
    bank (p.phase.get 0) = (C.before+j)%2 := by
  have read : P.recd (entry t.1.val+15) =
      readVec (heapVec t.1.val r 0 4 1) (.strong .relaxed .gpu) p.phase.told := by
    apply fun hm => (p.walk.path.record hm).2.2
    simp [Stage.actions,Stage.beginGrid]
  obtain ⟨a,ha,_⟩ := previous pa he lt (read_word read)
  exact K.stage_bank hr idx ha (p.phase.pick.num 0)

end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.prepare_bank
#print axioms Lachesis.Dispatch.Exchange.sanitize_bank
#print axioms Lachesis.Dispatch.Exchange.staged_bank
