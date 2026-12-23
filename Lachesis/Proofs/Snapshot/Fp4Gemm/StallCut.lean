import Proofs.Snapshot.Fp4Gemm.Front
import Proofs.Snapshot.Fp4Gemm.ByRoles
import Proofs.Snapshot.Fp4Gemm.Static.Timetable
import Proofs.Snapshot.Fp8Gemm.Moves.Pause

/-! # A launch that stopped for good, seen from its threads

A launch that hangs gives a view of the events done, and for each thread the record it stopped at (`Halt`): the record it waits
in, or the end of its run if it exited. What is known of such a view without its tapes: the records before the stop are whole
in it (`event`), a returned meeting has seen every lane of the warp there (`lane`, `came`), and past the stop no step of an
object is done (`near`). -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch}

theorem cancels_none : (program.body.all fun l => !(l.2 matches .tryCancel .. | .cpFenceProxy ..)) = true := by by_computation

theorem no_cancel (t : Thread ℓ) : ((ℓ.prog program).env t).NoCancel := fun g a mb cm mem => by
  have := List.all_eq_true.mp cancels_none _ mem
  simp at this

theorem no_proxy (g : Guard Nat) (a b : Src Nat) : (g,Instr.cpFenceProxy a b) ∉ program.body := fun mem => by
  have := List.all_eq_true.mp cancels_none _ mem
  simp at this

/-- A stall, its view, and the record each thread stopped at. -/
structure Halt (C : Stall (ℓ.prog program)) (v : View ℓ C.runs C.H) (live : Thread ℓ → Nat) (wins : Thread ℓ → Bool) : Prop where
  host : Host ℓ
  reckoned : Reckoned
  named : v.name = C.label
  actual : ∀ t, (v.run t).st = (C.tape t).st
  cut : ∀ t, C.Cursor t (live t)
  won : Elections ℓ program C.runs wins
  picks : Picks wins

theorem Halt.of_hangs (h : Host ℓ) (n : Reckoned) (hang : (ℓ.prog program).Hangs) : ∃ C v live wins, Halt (ℓ := ℓ) C v live wins := by
  obtain ⟨C⟩ := Stall.of_hangs hang
  obtain ⟨index,units⟩ := C.index.restrict C.total C.events C.stuck C.restricted
  obtain ⟨win,won⟩ := Warp.issued_winners C.run.later C.run.2.1
  have cut (t : Thread ℓ) : ∃ i, C.Cursor t i := by
    by_cases p : ∃ i, C.Waiting t i
    · exact p.imp fun i => C.at_wait
    have all := C.stuck.done_if_no_wait (t := t) fun _ b who => p (C.waiting b who)
    refine ⟨_,le_rfl,fun j k l ev _ old => ?_,.inr ⟨rfl,(C.stopped t all).resolve_right ?_⟩⟩
    · obtain ⟨b,hb⟩ := C.total (.own t j k l) (by simp [Prog.evAt,old])
      exact ⟨⟨b,all b (by rw [Exec.thOf,Prog.ev_own C.index.atName hb old])⟩,hb⟩
    rintro ⟨t',i,r,j,at_,_⟩
    exact Prog.noCancel_of no_cancel (fun t => ⟨_,(C.tape t).last_run⟩) t' i j r at_
  choose live cut using cut
  exact ⟨C,⟨C.label,index,units,fun t => ⟨(C.tape t).st,fun _ _ row => .inl ((C.tape t).step row)⟩,fun t => (C.tape t).start,C.run.2.1,
    C.run.later,C.admitted⟩,live,_,⟨h,n,rfl,fun _ => rfl,cut,won,Fp4.picks h win⟩⟩

namespace Halt
variable {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} (H : Halt C v live wins)
  {t t' : Thread ℓ} {i j k m : Nat} {r r' : StepOut Loc}
include H

theorem whole : ℓ.nthreads % 32 = 0 := by rw [H.host.threads]

theorem valid (row : (C.runs t)[m]? = some r) : Valid ((ℓ.prog program).env t) ((v.run t).st m) r ((v.run t).st (m+1)) := by
  rw [H.actual]; exact (C.tape t).step row

theorem clean (le : m ≤ live t) : ((v.run t).st m).fault = false := by rw [H.actual]; exact (H.cut t).clean le

theorem event (lt : m < live t) {ev : Ev Loc} (at_ : ownAt C.runs t m k j = some ev) : ∃ e, v.name e = .own t m k j := by
  rw [H.named]; exact (H.cut t).earlier lt at_

/-- A thread waits in one record alone, where it stopped. -/
theorem stop (wait : C.Waiting t i) : i = live t := by
  obtain ⟨b,k,j,pause,pos⟩ := wait
  obtain ⟨y,occ,ev⟩ := C.current pause pos
  rcases Nat.lt_trichotomy i (live t) with lt | eq | gt
  · obtain ⟨e,he⟩ := (H.cut t).earlier lt occ
    exact (pause.1 (C.index.inj (he.trans pos.symm) ▸ e.2)).elim
  · exact eq
  rcases (H.cut t).why with ⟨b',k',j',pause',pos'⟩ | ⟨len,_⟩
  · obtain ⟨y',occ',ev'⟩ := C.current pause' pos'
    exact (pause'.1 (pause.2.2 b' (C.index.part.events.order ev' ev (.inl gt)))).elim
  · have := C.record ⟨b,k,j,pause,pos⟩; omega

/-- A thread stopped inside its run waits there. -/
theorem waits (lt : live t < (C.runs t).length) : C.Waiting t (live t) := by
  rcases (H.cut t).why with wait | ⟨len,_⟩
  · exact wait
  · omega

/-- Past the stop nothing is done that a relaxed wait holds: no step of an object that reads, and no issue. -/
theorem past {e : {e // C.D e}} (held : Project.Held C.H t m e) : m ≤ live t := by
  by_contra! lt
  have stopped {f : {e // C.D e}} {k : Nat} {o : Ev Loc} (ev : C.H.ev f = .own t (t,m) k o) : False := by
    have pos : m < (C.runs t).length := by
      obtain ⟨i,_,eq,name,_⟩ := Prog.own_name v.index.atName ev
      cases eq
      exact v.index.record (e := f) (by rw [name]; rfl)
    obtain ⟨b,k',j',pause,pos'⟩ := H.waits (lt.trans pos)
    obtain ⟨y,occ,evb⟩ := C.current pause pos'
    have po := C.index.part.events.order evb (C.restricted.own_iff.mp ev) (.inl lt)
    exact pause.1 (C.events.before C.stuck b f.1 f.2 po)
  cases held with
  | object ev => exact stopped ev
  | asynchronous ev => exact stopped ev

theorem near (e : {e // C.D e}) (t : Thread ℓ) (m : Nat) (pos : (v.name e).record = some (t,m)) :
    m ≤ live t ∨ C.H.IsThread e ∧ ¬C.H.obj e := by
  cases n : v.name e with
  | init l => rw [n] at pos; cases pos
  | unit t' m' u j =>
    rw [n] at pos; cases pos
    exact .inl (H.past (v.index.heldUnit (v.run t) n))
  | own t' m' k j =>
    rw [n] at pos; cases pos
    by_cases obj : C.H.obj e
    swap
    · refine .inr ⟨?_,obj⟩
      have at' := v.index.atName e
      rw [n] at at'
      obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp at'
      exact ⟨t,_,_,_,Prog.ev_own v.index.atName n hx⟩
    have at' := v.index.atName e
    rw [n] at at'
    obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp at'
    have ev := Prog.ev_own v.index.atName n hx
    refine .inl (H.past (.object ev obj ?_))
    rw [Exec.obj,Exec.acc?,ev] at obj
    rw [Exec.Reads,Exec.acc?,ev]
    cases x <;> simp at obj ⊢
    rename_i a
    obtain ⟨fp,op⟩ := a
    cases op <;> simp_all [Op.obj,Op.reads,Op.rv?]

/-- A meeting that a thread passed: its record's arrival and its wait. -/
theorem meeting (lt : m < live t) {l : Loc} {o : Offer} {ins : Offers} (row : (C.runs t)[m]? = some r) (met : MeetR r l o ins) :
    l = .meet t.1 (t.2.val/32) (C.clock t m) ∧ ∃ k sm w, ownAt C.runs t m k 0 = some (.acc ⟨[l],.read sm (.wait (.reached 32)) w⟩) := by
  have valid := H.valid row
  obtain ⟨_,_,_,_,facts⟩ := stepFacts valid
  obtain ⟨_,_,loc,_⟩ := facts.meet _ _ _ met
  rw [Warp.env_meet,H.actual] at loc
  obtain ⟨k,_,sm,w,arrive⟩ := (arrival_or_fault valid met).resolve_right fun bad => by
    have := H.clean (t := t) (m := m+1) lt
    rw [this] at bad; cases bad.1
  refine ⟨loc,?_⟩
  subst loc
  obtain ⟨pre,y,ord,mt,post,shape,_⟩ := meet_word valid arrive (List.mem_singleton_self _)
  refine ⟨pre.length+1,if ord then .strong .acquire .cta else .weak,mt.2.2,?_⟩
  rw [ownAt,row,Option.bind_some,shape,List.append_assoc,List.getElem?_append_right (Nat.le_succ _),show pre.length.succ - pre.length = 1 by omega]
  simp only [syncEvs,Warp.env_meet,Warp.peers H.whole,H.actual]
  rfl

/-- Each lane of the warp made its offer at a meeting that a thread passed. -/
theorem lane (lt : m < live t) {l : Loc} {o : Offer} {ins : Offers} (row : (C.runs t)[m]? = some r) (met : MeetR r l o ins)
    (cta : t'.1.val = t.1.val) (warp : t'.2.val/32 = t.2.val/32) : ∃ i r' o' ins', i ≤ live t' ∧ (C.runs t')[i]? = some r' ∧ MeetR r' l o' ins' := by
  obtain ⟨rfl,k,sm,w,wait⟩ := H.meeting lt row met
  obtain ⟨b,hb⟩ := H.event lt wait
  obtain ⟨_,_,_,a,⟨i,k',s,u,eva,j',o₀,y,meet⟩,_⟩ := Warp.joined H.whole C.run.later v.index.part.events
    (Warp.covered_restrict C.events (C.events.before C.stuck) C.restricted) C.admitted (Prog.ev_own v.index.atName hb wait) (u := t') cta warp
  obtain ⟨r',row',at'⟩ := Option.bind_eq_some_iff.mp meet
  exact ⟨i,r',o₀,y,H.past (.object eva (by rw [Exec.obj,Exec.acc?,eva]; rfl) (by rw [Exec.Reads,Exec.acc?,eva]; rfl)),row',⟨_,_,at'⟩⟩

/-- A lane whose offer a returned meeting counted had come to that meeting. -/
theorem came (lt : m < live t) {l : Loc} {o o' : Offer} {ins ins' : Offers} (row : (C.runs t)[m]? = some r) (met : MeetR r l o ins)
    (row' : (C.runs t')[i]? = some r') (met' : MeetR r' l o' ins') : i ≤ live t' := by
  obtain ⟨_,_,_,_,facts⟩ := stepFacts (H.valid row')
  obtain ⟨_,_,loc,_⟩ := facts.meet _ _ _ met'
  rw [(H.meeting lt row met).1,Warp.env_meet] at loc
  obtain ⟨cta,warp,_⟩ := Loc.meet.inj loc
  obtain ⟨i',r₂,_,_,le,row₂,k₂,j₂,at₂⟩ := H.lane lt row met (t' := t') cta.symm warp.symm
  obtain ⟨k₁,j₁,at₁⟩ := met'
  obtain rfl : i' = i := meet_record (fun a b h => by simpa [Warp.env_meet] using h) (C.run.later t') (by rw [row₂]; exact at₂) (by rw [row']; exact at₁)
  exact le

/-- The first lane's offer came to every lane that passed a meeting. -/
theorem source (lt : m < live t) {l : Loc} {o : Offer} {ins : Offers} (at_ : ownAt C.runs t m 0 0 = some (.meet l o ins)) : (ins 0).isSome := by
  obtain ⟨r,row,at'⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨rfl,k,sm,w,wait⟩ := H.meeting lt row ⟨0,0,at'⟩
  obtain ⟨b,hb⟩ := H.event lt wait
  exact instance_full H.whole C.run.later C.run.2.1 v.index.part.events (Warp.covered_restrict C.events (C.events.before C.stuck) C.restricted)
    C.admitted at_ (Prog.ev_own v.index.atName hb wait) 0

/-- How far the view reaches, once the plain stores past the stops are known. -/
theorem reach (stray : ∀ e t m l, (v.name e).record = some (t,m) → live t < m → C.H.Writes e → C.H.In e l →
    ∃ o, 1024 ≤ o ∧ o < 33792 ∧ l = octet t.1.val o) : Reach v live where
  le t := (H.cut t).bound
  whole _ _ lt _ _ _ at_ := H.event lt at_
  came _ _ lt _ _ _ _ row met _ _ _ _ _ row' met' := H.came lt row met row' met'
  near := H.near
  stray := stray
  source _ _ lt _ _ _ at_ _ _ := H.source lt at_

end Halt
end Lachesis.Fp4
