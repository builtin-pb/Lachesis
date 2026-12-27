import Kernels.DeepSeekRouter.Words
import Kernels.DeepSeekRouter.Sync.PrivateOwner
import Kernels.DeepSeekRouter.Election
import Kernels.DeepSeekRouter.Producer.Contains

/-! # The eight private slots

A local read under examination may itself end the prefix. The issuing
thread already saved its decisions and nothing it can do later can
supply a byte of this read. -/

namespace Lachesis.Router.Producer
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {i j k n : Nat} {d : Trace g A.ℓ t} {r : Record}
    {a : Access Location Empty .thread} {l : Location} {P : Tracks H}

set_option maxHeartbeats 1200000 in
theorem Trace.Actual.private_store (ha : d.Actual i r)
    (hh : AllReduce.Record.Has r k (.acc a)) (hl : l ∈ localWord (S := S) t n)
    (hi : l ∈ a.fp) (hw : a.op.writes) (h : group t = 0) :
    a = ⟨localWord (S := S) t n,.write .weak (stored (d.detail h) n)⟩ := by
  obtain ⟨st,hs,hx⟩ := hh.mem
  cases ha with
  | pair =>
    obtain rfl := List.mem_singleton.mp hs
    simp only [List.mem_cons,List.not_mem_nil,or_false,Ev.acc.injEq] at hx
    rcases hx with rfl|rfl <;> cases hw
  | meet m _ =>
    obtain ⟨b,_,rfl⟩ := local_mem.mp hl
    unfold meetRecord at hs
    split at hs <;> simp [Dispatch.ballot,Dispatch.barrier,Dispatch.rendezvous,barEvs] at hs
    case' isTrue => rcases hs with rfl|rfl|rfl|rfl
    case' isFalse => rcases hs with rfl|rfl
    all_goals
      simp at hx
      subst a
      simp [History.meet,History.bar] at hi
  | save h' j _ =>
    obtain rfl := List.mem_singleton.mp hs
    obtain rfl := Ev.acc.inj (List.mem_singleton.mp hx)
    obtain rfl := local_inj hl hi
    rfl
  | raw | score | sum =>
    obtain rfl := List.mem_singleton.mp hs
    obtain rfl := Ev.acc.inj (List.mem_singleton.mp hx)
    exact (local_shared hl hi).elim
  | clear1 | clear2 | packedLo | packedHi | weight =>
    obtain rfl := List.mem_singleton.mp hs
    obtain rfl := Ev.acc.inj (List.mem_singleton.mp hx)
    exact (local_array hl hi).elim
  | signal | exit | wait =>
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hx
  | _ =>
    obtain rfl := List.mem_singleton.mp hs
    obtain rfl := Ev.acc.inj (List.mem_singleton.mp hx)
    cases hw

namespace Election
variable (E : Election P)

theorem earlier_record (ht : t.1.val = 0) {e : H.E} {x : Ev Location}
    (he : H.X.ev e = .own t (t,i) k x) (hi : i < (P t).cut) :
    (E.laneTrace t ht).Actual i ((P t).recd i) ∧ AllReduce.Record.Has ((P t).recd i) k x := by
  obtain ⟨j,hj⟩ := H.own_at he
  rw [ownAt,(P t).agree _ hi] at hj
  have hit : AllReduce.Record.Has ((P t).recd i) k x := ⟨_,hj⟩
  rcases ((E.path t ht).path.at_step (Nat.zero_le _)
    (hi.trans_le ((P t).upper (E.path t ht)))).2 with quiet|act
  · exact (hit.ne quiet).elim
  exact ⟨(E.laneTrace t ht).classified H ht act,hit⟩

theorem restore (ht : t.1.val = 0) (zero : group t = 0) (hn : n < 8)
    {e : H.E} {v : Val}
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨localWord (S:=S) t n,.read .weak .ret v⟩))
    (hs : savedAt ((E.laneTrace t ht).detail zero).groups (Trace.start g A.ℓ t) n < i)
    (hi : i ≤ (P t).cut)
    (bound : stored ((E.laneTrace t ht).detail zero) n < 288) :
    v = .num (stored ((E.laneTrace t ht).detail zero) n) := by
  let d := E.laneTrace t ht
  let j := savedAt (d.detail zero).groups (Trace.start g A.ℓ t) n
  let w := stored (d.detail zero) n
  have save := ((E.path t ht).path.record (d.has_save zero n hn)).2.2
  obtain ⟨s,sv⟩ := H.earlier ev (m := j) (n := 0) (j := 0)
    (z := .acc ⟨localWord (S:=S) t n,.write .weak w⟩) (.inl hs)
    (by rw [ownAt,(P t).agree _ (hs.trans_le hi),save]; rfl)
  have ca := H.ok.po_acc_cause (H.po sv ev (.inl hs)) sv ev (by rw [proxy,sv])
    (by rw [proxy,ev]) (by rw [Exec.address,Exec.address,sv,ev]; rfl)
  have read : H.X.Reads e := by simp [Reads,acc?,ev,Op.reads]
  have val : H.X.rv e = v := by simp [rv,acc?,ev,Op.rv?]
  rw [← val]
  refine from_words H.ok read (local_fp ev) (fun _ h => local_bits H h) ?_ ?_
  · simp only [localWord,List.length_map,List.length_range]; omega
  intro f l rf
  obtain ⟨wr,_,hit,hl⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,local_fp ev] at hl
  have notInit : ¬H.X.IsInit f := by
    intro ini
    refine H.ok.no_read_init rf ini ?_ (by rw [In,local_fp sv]; exact hl) ?_ ?_ ca
    · simp [Writes,acc?,sv,Op.writes]
    · rintro ⟨_,_,he⟩; rw [sv] at he; cases he
    · rintro rfl; rw [sv] at ev; exact hs.ne (Prod.mk.inj (Event.own.inj ev).2.1).2
  obtain ⟨u,b,c,a,hf⟩ := H.writer notInit wr
  obtain ⟨byteloc,_,rfl⟩ := local_mem.mp hl
  have heq := (H.local_owner (t:=t) hf hit).1; subst u
  have before := H.local_earlier hf ev rf
  obtain ⟨act,has⟩ := E.earlier_record ht hf (before.trans_le hi)
  have own := (inferInstance : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some t.1.val,.byte (depot S.launches[t.1].d).name (some (row t,some (tid t))) (4*n+byteloc)))
  obtain rfl := act.private_store has hl
    (own.mem.mp (by rwa [In,fp_own hf] at hit)) (by simpa [Writes,acc?,hf] using wr) zero
  exact ⟨local_fp hf,by rw [wv,acc?,hf]; rfl⟩

end Election
end Lachesis.Router.Producer
