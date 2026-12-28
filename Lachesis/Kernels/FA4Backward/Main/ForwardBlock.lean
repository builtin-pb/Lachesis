import Kernels.FA4Backward.Main.ForwardFinish
import Kernels.FA4Backward.Main.MeetingSafeClippedShape

/-! # Blockers inside the role programs

A thread-local action can stall only at a parity test. Warp votes
are at stage 1, except for the tensor instructions where the issue
precedes the vote. The other possible stalls are counted syncs. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Warp Named

set_option maxRecDepth 12288
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread} {a : Act}
  {i j k n pc x m : Nat} {r : Record} {u : Told} {ord test : Bool}
  {z : Lachesis.Access Place Empty .thread}

def PollAt (D : Setup S) (t : S.Thread) (i : Nat) :=
    ∃ c p sc odd rd, p ∈ Init.offsets ∧
      (actions D t)[i]? = some (.poll (sharedBytes c p 8) sc odd rd)

theorem unjoined (h : Active D t) (ha : (actions D t)[i]? = some a)
    (non : point a = none) (sh : shape t a m r) (atJ : (r.own[k]?).bind (·[j]?) = some (.acc z))
    (blocked : z.2.blocks = true) : PollAt D t i := by
  obtain ⟨_,all⟩ := Reduction.index h
  have mem := Script.member atJ
  have simple (d : Direct (.acc z)) : False := by
    rcases d z rfl with ⟨_,op⟩|⟨_,op⟩ <;> simp [op,Op.blocks] at blocked
  rcases all _ _ ha with y|⟨_,_,_,send⟩
  · cases y with
    | take | stop | give | gate => cases non
    | load => obtain ⟨_,rfl⟩ := sh; simp [handleRead] at mem; subst z; cases blocked
    | basic b =>
      cases b with
      | elect | broadcast | first | bar | send | recv | tcLoad | tcStore | tcWait | warpBarrier =>
        cases non
      | poll port => exact ⟨_,_,_,_,_,port,ha⟩
      | start | exit | fence | commit | wait | seed =>
        obtain ⟨rfl,_⟩ := sh
        simp [Entry.start,exitRecord,Reduce.commit,Reduce.wait,Main.seed] at mem <;>
          (subst z; cases blocked)
      | store4 =>
        obtain ⟨⟨_,rfl⟩,_⟩ := sh
        exact (simple (Direct.write mem)).elim
      | stats =>
        obtain ⟨⟨_,rfl⟩,_⟩ := sh
        exact (simple (Direct.read mem)).elim
      | signal =>
        obtain ⟨⟨_,rfl⟩,_⟩ := sh
        simp [signalRecord] at mem
        subst z; cases blocked
      | report | tile | bulk | peer =>
        obtain ⟨⟨_,rfl⟩,_⟩ := sh
        simp [reported,Tile.record,Load.record,Compute.copyRecord,tileRec] at mem
      | score | kv | dq =>
        obtain ⟨⟨_,_,rfl⟩,_⟩ := sh
        simp [Product.record] at mem
  obtain ⟨_,_,_,_,_,rfl⟩ := send.resolve h sh
  simp [Reduce.bulk,Bulk.record] at mem

def Vote (σ : Stall S) (t : S.Thread) (m : Nat) : Prop :=
    ∃ b i k sem v, σ.X.Blocked σ.D σ.G b ∧
      σ.X.ev b = .own t (t,i) k (.acc ⟨[(S.prog.env t).meet full m],
        .read sem (.wait (.reached ((S.prog.env t).peers full))) v⟩)

private theorem choice {tail : List (List (Ev Place))}
    (hz : Ev.acc z ∈ (Main.sync t m pc x ord u tail test).own.flatten)
    (block : z.2.blocks = true) :
    (∃ s v, z = ⟨[(S.prog.env t).meet full m],
      .read s (.wait (.reached ((S.prog.env t).peers full))) v⟩) ∨
      Ev.acc z ∈ tail.flatten := by
  unfold Main.sync at hz
  dsimp only at hz
  split at hz
  · rw [List.flatten_append] at hz
    rcases List.mem_append.mp hz with first|rest
    · simp [syncEvs,meetEv] at first
      rcases first with rfl|rfl
      · cases block
      exact .inl ⟨_,_,rfl⟩
    exact .inr rest
  simp [meetEv] at hz

open private Cluster.classified Cluster.Early from Kernels.FA4Backward.Main.NamedFoot in
open private Cluster.before from Kernels.FA4Backward.Main.NamedIndex in
open private Cluster.marked from Kernels.FA4Backward.Main.NamedEvents in
private theorem early_cluster (h : Active D t)
    (ha : (actions D t)[i]? = some a)
    (hr : (σ.runs t)[n]? = some r) (sh : shape t a m r)
    (atJ : (r.own[k]?).bind (·[j]?) = some (.acc z))
    (hit : Cluster.word t x ∈ z.fp) : i < atTake D t := by
  rcases Cluster.classified (u:=t) (n:=x) (H:=σ.H) h (List.mem_of_getElem? hr) with
    off|⟨_,pc,hp,d,ins,met⟩
  · obtain ⟨st,hs,hz⟩ := Option.bind_eq_some_iff.mp atJ
    exact (off.2 _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hz) _ hit rfl).elim
  have miss := Cluster.before hp ha (Cluster.marked sh met atJ hit)
  exact Nat.lt_succ_of_lt (List.getElem?_eq_some_iff.mp miss).1

/-- Up to the tail, before the second visit to the handle gate. -/
def inside (D : Setup S) (t : S.Thread) (i : Nat) :=
  (warp t = 12 → i < atStop D t) ∧ (warp t < 12 → i < atClose D t)

theorem middle (h : Active D t) (before : σ.Earlier 1) (mid : inside D t i)
    (p : Pending σ D t i) :
    PollAt D t i ∨
    (∃ a x, (actions D t)[i]? = some a ∧ point a = some x ∧ Vote σ t (slot D t i)) ∨
    ∃ b, Seat t b ∧ (1 ≤ b.val ∧ b.val ≤ 4) ∧ Tag D t b i true := by
  have bound : atTake D t ≤ i :=
    le_of_not_gt fun e => prior_common h before _ e p
  have ordinary {a : Act} {x : Point} (ha : (actions D t)[i]? = some a)
      (hp : point a = some x) (hx : ordinaryPC x = false) : False := by
    obtain ⟨hw,⟨eq,_⟩|⟨eq,_⟩|⟨eq,_⟩⟩ := identify ha hp hx
    · rw [eq] at p; exact allocated h before hw p
    · exact (mid.1 hw).ne eq
    unfold atFree at eq
    have := mid.1 hw
    omega
  have special (st : Seat t 5) (w : Bool) (tag : Tag D t 5 i w) : False := by
    have lt : i < atClose D t := by
      by_cases hw : warp t = 12
      · rw [atClose,ite_eq_left hw]
        exact Nat.lt_succ_of_lt (mid.1 hw)
      have cap : tid t < 416 := st.high
      exact mid.2 (by unfold warp at *; omega)
    have earlier := tag.lt lt
    rw [phase_close h st] at earlier
    have eq := tag.unique (gate_at D st) (by rw [phase_gate]; omega)
    exact gate_done h before st (eq ▸ p)
  obtain ⟨a,ha,b,wait,bad,n,k,j,y,r,ev,hr,atJ,sh⟩ := p
  have block := wait.1.2.1
  cases y <;> simp [blocks,acc?,ev] at block
  case acc z =>
    have joined (x) (hp : point a = some x)
        (e : ∃ s v, z = ⟨[(S.prog.env t).meet full (slot D t i)],
          .read s (.wait (.reached ((S.prog.env t).peers full))) v⟩) :
        ∃ a x, (actions D t)[i]? = some a ∧ point a = some x ∧ Vote σ t (slot D t i) := by
      obtain ⟨_,_,rfl⟩ := e
      exact ⟨a,x,ha,hp,b,_,_,_,_,bad,ev⟩
    have mem := Script.member atJ
    have site := Named.Site.all D t a (List.mem_of_getElem? ha)
    cases site with
    | plain | load => exact .inl (unjoined h ha rfl sh atJ block)
    | take => exact (ordinary ha (x:=.check 761 (Nat.pair 512 (base t+288))) rfl rfl).elim
    | stop => exact (ordinary ha (x:=.check 1595 0) rfl rfl).elim
    | give => exact (ordinary ha (x:=.check 1609 (Nat.pair 512 0)) rfl rfl).elim
    | @bar pc bid w st last =>
      by_cases eq : bid = 5
      · subst bid
        exact (special st _ ⟨last,_,ha⟩).elim
      have small := st.which
      simp only [List.mem_cons,List.not_mem_nil,or_false] at small
      have ne : bid.val ≠ 5 := fun e => eq (Fin.ext e)
      have yes := Bool.eq_true_of_not_eq_false (mt last eq)
      cases yes
      exact .inr (.inr ⟨_,st,by omega,nofun,_,ha⟩)
    | broadcast =>
      obtain ⟨_,rfl⟩ := sh
      obtain ⟨_,w,d,v,stuck,ew⟩ := Stall.shuffle_wait wait bad ev hr atJ
      exact .inr (.inl ⟨_,_,ha,rfl,w,d,1,_,_,stuck,ew⟩)
    | tcLoad | tcStore =>
      first
      | obtain ⟨⟨_,_,rfl⟩,_⟩ := sh
      | obtain ⟨⟨_,rfl⟩,_⟩ := sh
      all_goals
        simp only [Reduce.tcRead,Reduce.tcWrite,Reduce.issue,List.flatten_cons,List.mem_append,
          List.mem_singleton,reduceCtorEq,false_or] at mem
        rcases choice mem block with e|never
        · exact .inr (.inl (joined _ rfl e))
        cases never
    | elect | warpBarrier | tcWait | send | first =>
      obtain ⟨⟨_,rfl⟩,_⟩ := sh
      rcases choice mem block with e|rest
      · exact .inr (.inl (joined _ rfl e))
      simp [regJoin,Main.send] at rest <;>
        (subst z; cases block)
    | @recv pc g =>
      have saved := sh
      obtain ⟨⟨_,rfl⟩,_⟩ := sh
      rcases choice mem block with e|rest
      · exact .inr (.inl (joined _ rfl e))
      simp [Main.recv] at rest
      subst z
      exact (bound.not_gt (early_cluster (σ:=σ) h ha hr saved atJ
        (x:=g) (by change Cluster.word t g ∈ [(S.prog.env t).round g]; rw [Cluster.round_word h]; simp))).elim

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.middle
