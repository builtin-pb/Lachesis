import Kernels.DeepSeekRouter.Touches
import Kernels.DeepSeekRouter.Producer.Delivered

/-! # Reads of the tables of sigmoid, score and group sum -/

namespace Lachesis.Router.Producer
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {P : Tracks H} {t u : S.Thread} {i j k n v : Nat} {w : Val}
    {a : Access Location Empty .thread} {e f : H.E} {l : Location}
    {s : KLaunch} {d : Trace g s t} {r : Record} {fp : List Location}

theorem Trace.Actual.store_one (h : d.Actual i r)
    (hit : AllReduce.Record.Has r 0 (.acc ⟨fp,.write .weak v⟩)) : ∃ z, r.own[0]? = some [z] := by
  cases h with
  | meet m _ => cases meet_object m hit
  | pair =>
    obtain ⟨st,hs,hx⟩ := hit.mem
    obtain rfl := List.mem_singleton.mp hs
    rcases List.mem_cons.mp hx with h|h
    · cases (Access.mk.inj (Ev.acc.inj h)).2
    cases (Access.mk.inj (Ev.acc.inj (List.mem_singleton.mp h))).2
  | _ => exact ⟨_,rfl⟩

namespace Election
variable (E : Election P) (F : Frame H)
include E F

theorem once (ht : t.1.val = 0) {x}
    (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨fp,.write .weak v⟩))
    (hf : H.X.ev f = .own t (t,i) 0 x) : e = f := by
  have hi := (E.ordinary F ht he rfl).1
  obtain ⟨act,hit⟩ := E.earlier_record ht he hi
  obtain ⟨_,one⟩ := act.store_one hit
  exact H.same_event he hf ⟨_,(P t).agree _ hi,one⟩

theorem unique_post (ht : t.1.val = 0)
    (pub : Publish (E.laneTrace t ht) i n v)
    (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨sharedWord (S:=S) t n,.write .weak v⟩))
    (hl : l ∈ sharedWord (S:=S) t n)
    (wf : H.X.Writes f) (ni : ¬H.X.IsInit f) (hit : H.X.In f l) : e = f := by
  have sp := shared_space H hl
  obtain ⟨u,j,k,a,hf,no,where_⟩ := H.payload ni (.inr wf) hit (.inl (by rw [sp]; decide))
  have hu : u.1.val = 0 := by
    obtain ⟨_,_,rfl⟩ := shared_mem.mp hl
    simpa [ht,eq_comm] using where_
  obtain ⟨rfl,h⟩ := E.data_at F hu hf no hit
  rw [sp] at h
  cases h with
  | take => simp [Writes,acc?,hf,Op.writes] at wf
  | post post =>
    rw [In,shared_fp hf] at hit
    obtain ⟨eq,idx⟩ := Publish.owner H ht hu pub post hl hit
    subst u
    obtain ⟨eq,_⟩ := Publish.same H ht pub post idx
    subst j
    exact E.once F ht he hf

theorem shared_read : E.SharedRead := by
  intro t u ht hu i j n v w e f cta pub after he hf bound
  have eq := same_word (t:=t) (u:=u) (Fin.ext (ht.trans hu.symm)) cta n
  have caused := E.order F ht hu cta pub after he hf
  have rd : H.X.Reads f := by simp [Reads,acc?,hf,Op.reads]
  have wr : H.X.Writes e := by simp [Writes,acc?,he,Op.writes]
  have rv : H.X.rv f = w := by simp [Exec.rv,acc?,hf,Op.rv?]
  rw [← rv]
  refine from_words H.ok rd ((shared_fp hf).trans eq.symm) (fun _ h => shared_bits H h) ?_ ?_
  · unfold sharedWord
    split_ifs <;> simpa using bound
  intro b l rf
  obtain ⟨wb,_,lb,lf⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,shared_fp hf,← eq] at lf
  have ni : ¬ H.X.IsInit b := by
    intro ini
    exact H.ok.no_read_init rf ini wr (by rwa [In,shared_fp he]) (not_init_own he)
      (by rintro rfl; simp [Writes,acc?,hf,Op.writes] at wr) caused
  have same := E.unique_post F ht pub he lf wb ni lb
  subst b
  exact ⟨shared_fp he,by simp [wv,acc?,he]⟩

end Election
end Lachesis.Router.Producer
#print axioms Lachesis.Router.Producer.Election.shared_read
