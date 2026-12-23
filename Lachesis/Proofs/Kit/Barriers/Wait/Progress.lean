import Proofs.Kit.Barriers.Trace.Guided
import Proofs.Kit.Barriers.Wait.Sparse
import Proofs.Kit.Barriers.Close

/-!
# Word of a waiting event

If an actual wait is absent from the restriction, an earlier test on
that word is still there. Only an mbarrier needs this case.
-/

namespace Lachesis.Flow.Barriers.Blocks

open Exec.Protocol Prog Front

variable {Q E : Type} [DecidableEq Q] {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {v : String} {finish : Q} {g : Schedule Q LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {entry : BarId} {m : Nat} {offsets : List Nat}
  {h : Blocks s d ℓ v finish}
  {win : Nat → Nat → Fin 32}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {tr : Fin ℓ.nctas → Script g}

theorem Selected.home {stop}
    (selectedRun : h.Selected g (fun _ => true) win tape G name stop f tr)
    (known : Recorded (ℓ := ℓ) G v g.mode stop)
    (hr : (ℓ.prog d).Runs runs) (B : Exec.Protocol.Prefix (ℓ.prog d) runs G) (ha : G.Admitted)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (setup : Startup s.crew s.sketch.start g entry m offsets)
    (reserve : ∀ (j : Fin ℓ.nctas) b, b ∈ offsets → Reserved G (LocalWord.fp v j (.mb b)))
    (fence : Fenced G entry) (j : Fin ℓ.nctas)
    {q : Stamp LocalWord Nat} (mem : q ∈ (tr j).trace) (i n : Nat) :
    let t := h.thread j q.role i
    let chart := f.chart f.marks name (h.thread j) (wins (ℓ := ℓ) win j)
    let code := (tr j).trace.map Stamp.toPacket
    let layout := chart.layout s.crew code G
    let p := layout.plan g.mode (tr j).trace
    (p.Active q.word ∨ (g.mode q.word).named = false ∧ ∃ a k sc bit u,
       G.ev a = .own t (t,n) k
         (.acc ⟨f.atWord t q.word,.read (.strong .relaxed sc) (.test (.parity bit)) u⟩)) →
    ∃ z, p.Word G q.word z ∧ ∀ l, G.In z l ↔ l ∈ f.atWord t q.word := by
  intro t chart code layout p touch
  have proj := selectedRun.projects known hr B ha inj hn setup reserve fence j
  obtain ⟨_,hf,limit,placed,_,_,accounts,loc⟩ := id selectedRun
  rw [marks_all] at proj accounts loc
  have inRange := setup.listed _ (tr j).path _ (List.mem_map_of_mem mem)
  have atWord : f.atWord t = LocalWord.fp v j := placed _
  rw [atWord] at touch ⊢
  rcases touch with active | ⟨notNamed,a,k,sc,bit,u,ev⟩
  · obtain ⟨z,w⟩ := proj.word q.word active
    refine ⟨z,w,fun l => ?_⟩
    obtain ⟨e,he⟩ := active
    have eq : G.SameFp e z := he.elim (w.arr e) (w.wait e)
    exact (eq l).symm.trans (by rw [Exec.In,loc.atWord (j := j) he])
  obtain ⟨begins,reads,indexed,acc⟩ := accounts j
  cases hw : q.word with
  | bar b =>
    rw [hw] at inRange notNamed
    obtain ⟨_,kind⟩ : b < 16 ∧ (g.mode (.bar b)).named := by simpa [LocalWord.listed] using inRange
    simp [kind] at notNamed
  | mb b =>
    rw [hw] at ev inRange
    have listed : b ∈ offsets := of_decide_eq_true inRange
    obtain ⟨_,_,_,_,_,_,aligned,_⟩ := setup.owner reads.winner (setup.covers b listed)
    have byte : Loc.byte v (some (j,none)) b ∈ LocalWord.fp v j (.mb b) := by
      simp [LocalWord.fp,aligned]
    have interim := h.founded hr B ha inj hn hf (limit.symm ▸ known.reads) known.seeds placed win tr setup setup.named fence j b
      listed (reserve j b listed) (selectedRun.starts j)
    rw [marks_all] at interim
    obtain ⟨z,word,born⟩ := interim begins reads indexed acc loc rfl
      ⟨a,_,by rw [Exec.In,Exec.fp,ev]; exact byte,byte,.inl (by simp [Exec.Reads,Exec.acc?,ev,Op.reads])⟩
    exact ⟨z,word,fun _ => by rw [Exec.In,(known.seeds.info born).1]⟩

end Lachesis.Flow.Barriers.Blocks

/-!
## Roles with no pending events

Work within the CTA of an actual wait. Its cluster cannot have been
cancelled. Exit then suffices to establish every promised seat, even
if other clusters have no trace at all.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog Front

variable {Q E : Type} {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {v : String} {finish : Q} {g : Schedule Q LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {D : E → Prop} {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {h : Blocks s d ℓ v finish}
  {win : Nat → Nat → Fin 32}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {code : Fin ℓ.nctas → EventList}
  {j : Fin ℓ.nctas} {r : Nat}

def Paused {Th Cta Clu L : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
    [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
    (G : Exec (ids Th Cta Clu L) E) (D : E → Prop) (th : Nat → Nat → Th)
    (size : Nat → Nat) (r : Nat) :=
  ∃ b i, i < size r ∧ G.WaitsAt D b ∧ G.thOf b = some (th r i)

namespace Blocks

theorem liveRole (h : Blocks s d ℓ v finish) (he : (ℓ.prog d).Executes runs G) (hang : G.HangAt D) :
    ∃ j r, r < s.crew.roles ∧ Paused G D (h.thread j) s.crew.size r ∧
      (ℓ.prog d).Started runs ((ℓ.prog d).clu j) := by
  have pending := hang.held
  obtain ⟨_,_,_,⟨e,he',nd⟩,_⟩ := hang
  obtain ⟨b,hb,_⟩ := pending e he' nd
  obtain ⟨t,_,_,_,ev⟩ := hb.thread
  obtain ⟨j,r,i,hr,hi,rfl⟩ := h.cover t
  exact ⟨j,r,hr,⟨b,i,hi,hb,by simp [Exec.thOf,ev]⟩,he.started ev⟩

theorem Complete.idle {stop}
    (acct : h.Complete g win tape H (name ∘ Subtype.val) stop f code)
    (ends : Ends G D runs stop)
    (hr : (ℓ.prog d).Runs runs) (hang : G.HangAt D)
    (inj : Function.Injective name)
    (hc : ∀ x, ((ℓ.prog d).evAt runs x).isSome → ∃ a, name a = x)
    (hn : ∀ a, (ℓ.prog d).evAt runs (name a) = some ((G.ev a).mapE name))
    (hf : f.Valid runs (name ∘ Subtype.val) H)
    (exit : ∀ t, (∀ u i, ¬(ℓ.prog d).Cancels runs u i ((ℓ.prog d).clu ((ℓ.prog d).cta t))) →
      (∀ e, G.thOf e = some t → D e) → Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length))
    (started : (ℓ.prog d).Started runs ((ℓ.prog d).clu j))
    (role : r < s.crew.roles) (idle : ¬Paused G D (h.thread j) s.crew.size r) :
    let chart := f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) (h.thread j) (wins (ℓ := ℓ) win j)
    chart.Through s.crew (code j) r (code j).length := by
  intro chart i hi
  let t := h.thread j r i
  have done := hang.done_if_no_wait (t := t) (fun b hb atT => idle ⟨b,i,hi,hb,atT⟩)
  have exited := exit t (fun _ _ => hr.2.2.live started) done
  have complete := acct.2.2.2.1 t (by simp [ends.quiet t done,untilLive,(tape t).until_exit exited,exited])
  obtain ⟨eqr,eqi⟩ := h.coords j role hi
  rw [show t.2.val/32 = r from eqr,show t.2.val%32 = i from eqi] at complete
  rw [offset,List.take_length]
  exact Report.exited hang inj hc hn hf (fun _ _ h => h) done complete

end Blocks

end Lachesis.Flow.Barriers

/-!
## Answer from a single live CTA

A local proof may exhibit an answer directly, or bring the earliest
outstanding wait of its warp to the stamped script. The restriction
used throughout is the one in the definition of a hang.
-/

namespace Lachesis.Flow.Barriers.Blocks

open Exec.Protocol Prog Front

variable {Q E : Type} [DecidableEq Q] {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {v : String} {finish : Q} {g : Schedule Q LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {D : E → Prop} {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {h : Blocks s d ℓ v finish}
  {entry : BarId} {m : Nat} {offsets : List Nat}
  {win : Nat → Nat → Fin 32}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {code : Fin ℓ.nctas → EventList}

def Local (h : Blocks s d ℓ v finish)
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e})
    (win : Nat → Nat → Fin 32) (code : Fin ℓ.nctas → EventList) :=
  ∀ j r, r < s.crew.roles → Paused G D (h.thread j) s.crew.size r →
    (∃ b, G.WaitsAt D b ∧ G.AnswersLast H b) ∨
    First G H (h.thread j) s.crew (code j) (wins (ℓ := ℓ) win j) (LocalWord.fp v j) r

theorem Complete.answer {stop}
    (acct : h.Complete g win tape H (name ∘ Subtype.val) stop f code)
    (ends : Ends G D runs stop)
    (sources : ∀ tr, h.Selected g (fun _ => true) win tape H (name ∘ Subtype.val) stop f tr →
      Recorded (ℓ := ℓ) H v g.mode stop)
    (ready : s.Evidence d g)
    (setup : Startup s.crew s.sketch.start g entry m offsets)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
    (hang : G.HangAt D) (hp : G.RestrictsTo D H) (ha : H.Admitted)
    (inj : Function.Injective name)
    (hc : ∀ x, ((ℓ.prog d).evAt runs x).isSome → ∃ a, name a = x)
    (hn : ∀ a, (ℓ.prog d).evAt runs (name a) = some ((G.ev a).mapE name))
    (exit : ∀ t, (∀ u i, ¬(ℓ.prog d).Cancels runs u i ((ℓ.prog d).clu ((ℓ.prog d).cta t))) →
      (∀ e, G.thOf e = some t → D e) → Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length))
    (reserve : ∀ (j : Fin ℓ.nctas) b, b ∈ offsets → Reserved H (LocalWord.fp v j (.mb b)))
    (fence : Fenced H entry)
    (step : h.Local G H win code) : ∃ b, G.WaitsAt D b ∧ G.AnswersLast H b := by
  obtain ⟨j,r,hr',paused,live⟩ := h.liveRole he hang
  have B := Exec.Protocol.Prefix.stall he hang hp
  have restriction := Report.restriction hp hn
  have unique := inj.comp (Subtype.val_injective (p := D))
  let chart := f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) (h.thread j) (wins (ℓ := ℓ) win j)
  obtain ⟨paths,reads,_,_,all⟩ := id acct
  obtain ⟨_,ok⟩ := ready.phases
  obtain ⟨tr,label⟩ := g.scripts ready.valid ok paths
  let accepts := chart.Candidate s.crew (code j) G H g.mode (tr j).trace
  have sel := all tr label
  obtain ⟨_,hf,limit,_,_,_,_,loc⟩ := id sel
  rw [marks_all,show (fun j => (tr j).trace.map Stamp.toPacket) = code from funext label] at loc
  have idx := ready.indexed (paths j) (label j) (tr j).checked (reads j).winner
  have known := sources tr sel
  have proj := sel.projects known hr B ha unique restriction setup reserve fence j
  rw [marks_all,label] at proj
  by_contra no
  have front w (hw : w < s.crew.roles) (stuck : Paused G D (h.thread j) s.crew.size w) :
      ∃ q, q.role = w ∧ accepts q ∧ chart.Through s.crew (code j) w q.rank :=
    Report.first he hang hp inj hc hn hf (limit.symm ▸ ends) (reads j) idx hw
      (fun arr => loc.atWord (j := j) (.inl arr)) ((step j w hw stuck).resolve_left no)
  obtain ⟨q,_,works,_⟩ := front r hr' paused
  obtain ⟨x,⟨b,i,n,t,hb,stopped,other⟩,supply⟩ := Chart.first (reads j) idx accepts
    (fun w hw => or_iff_not_imp_left.mpr (fun ne => front w hw (by
      by_contra quiet
      exact ne (acct.idle ends hr hang inj hc hn hf exit live hw quiet)))) ⟨q,works⟩
  have home := sel.home known hr B ha unique restriction setup reserve fence j stopped.mem i n
  rw [label] at home
  have p := Report.pending he hang hp inj hn hf (reads j) idx stopped hb home other supply
  exact no ⟨b,hb,p.answer ha proj (tr j).checked⟩

end Lachesis.Flow.Barriers.Blocks
