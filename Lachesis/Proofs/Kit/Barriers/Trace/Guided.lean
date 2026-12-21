import Proofs.Kit.Barriers.Trace.Placement
import Proofs.Kit.Barriers.Trace.Project
import Proofs.Kit.Barriers.Wait.Minimal

/-!
# Every use of a shared word is after its physical initialization

The account, including the script per block, fixes the schedule on
which the independent entry proof runs. The location of the entry
word itself is proved separately from the launch.
-/

namespace Lachesis.Flow.Barriers.Blocks

open Exec.Protocol Prog Front

variable {Q R E : Type} [DecidableEq R] {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {v : String} {finish : Q} {a : Schedule R LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {entry : BarId} {m : Nat} {offsets : List Nat} {use : LocalWord → Bool}

theorem founded (h : Blocks s d ℓ v finish)
    (hr : (ℓ.prog d).Runs runs) (B : Exec.Protocol.Prefix (ℓ.prog d) runs G) (ha : G.Admitted)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (hf : f.Valid runs name G) (inside : CutReads G f.limit)
    (seeds : Initializers (ℓ := ℓ) G v a.mode)
    (placed : ∀ t, f.atWord t = LocalWord.fp v t.1)
    (win : Nat → Nat → Fin 32) (tr : Fin ℓ.nctas → Script a)
    (setup : Startup s.crew s.sketch.start a entry m offsets)
    (kind : (a.mode (.bar entry.val)).named)
    (fence : Fenced G entry)
    (j : Fin ℓ.nctas) (b : Nat) (listed : b ∈ offsets)
    (reserve : Reserved G (LocalWord.fp v j (.mb b)))
    (starts : ∀ r i, r < s.crew.roles → i < s.crew.size r →
      f.Starts (h.thread j r i) use ((s.crew.lane r i (i == wins (ℓ := ℓ) win j r)).first a s.sketch.start).2.2) :
    let marks t := (f.marks t).filter (selected use ∘ Prod.snd)
    let chart k := f.chart marks name (h.thread k) (wins (ℓ := ℓ) win k)
    let code k := (tr k).trace.map Stamp.toPacket
    let layout k := (chart k).layout s.crew (code k) G
    let plan k := (layout k).plan a.mode (tr k).trace
    (opening a).1 <+: code j → (chart j).Reads s.crew (code j) runs G →
    s.crew.Indexed (chart j).winner (code j) a.mode (tr j).trace →
    (layout j).Accounts a.mode (tr j).trace G →
    Located plan G (fun k => LocalWord.fp v k) use →
    use (.mb b) →
    (∃ e l, G.In e l ∧ l ∈ LocalWord.fp v j (.mb b) ∧ (G.Reads e ∨ G.IsMbarInit e)) →
      ∃ z, (plan j).Word G (.mb b) z ∧ Initializes (ℓ := ℓ) G v j b z := by
  intro marks chart code layout plan begins H D acc loc kept touch
  obtain ⟨_,early⟩ := setup.first
  have front := a.starts_ok early (tr j).path
  have post {e} (arr : (plan j).Arr (.bar entry.val) e) : G.IsThread e ∧ G.obj e ∧ G.Reads e ∧ G.tcgen05 e = false := by
    obtain ⟨_,modifies⟩ := acc.modifies D.cert arr
    have hit : G.In e (.bar j entry) := by
      rw [Exec.In,loc.atWord (j := j) (.inl arr)]
      simp [LocalWord.fp,entry.isLt]
    exact ⟨(B.named hr h.unpaired modifies.ni (.inl modifies.reads) hit).2.2.2.1,modifies.obj,modifies.reads,
      acc.plain D.cert arr⟩
  have publish : ∀ {k e}, (plan j).wait (.bar entry.val) k e → (plan j).Reached G (.bar entry.val) k e :=
    loc.early (tr := tr) (f := layout) B hr h.unpaired ha acc kind early
  have owns := setup.covers b listed
  refine loc.shared (Initializes (ℓ := ℓ) G v j b) kept (acc.arrives D.cert)
    touch reserve (fun hz => ⟨hz.1,(seeds.info hz).1,(seeds.info hz).2.1⟩)
    (fun x y => seeds.unique x y) (fun z hit byte => ⟨z,_,hit,byte⟩) ?_
  intro e l read hit inWord
  obtain ⟨strong,proxy,cta,obj,fp,mem,r,i,n,p,hro,hi,mark,effect,src⟩ :=
    h.touches placed B hf hn inside inj reserve kept read hit inWord
  obtain ⟨x,k,o,hx,next⟩ := src
  have different : (∀ u, p ≠ .post (.bar entry.val) u) ∧ p ≠ .wait (.bar entry.val) none := by
    rcases effect with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
  have meet := setup.meeting (win := (chart j).winner) begins hro hi
  obtain ⟨w,y,seen,present,po,readY⟩ := Chart.entered B.events H hro hi meet mark different hx
  obtain ⟨z,born,_,path⟩ := Report.published hf setup.toPrepared starts B begins front owns hro hi D seen
    ⟨H,present,publish,post⟩
  obtain ⟨init,home,here⟩ := h.installed placed B born
  have wait : (plan j).Wait (.bar entry.val) y := by
    obtain ⟨q,hq,rfl,hword,hw,pos,phase⟩ := D.meeting front hro hi meet m (Nat.lt_succ_self _)
    exact ⟨_,q,hq,hword,phase,⟨none,hw⟩,i,_,_,hi,by rw [pos]; exact seen,present⟩
  have atY : G.In y (.bar j entry) := by
    rw [Exec.In,loc.atWord (j := j) (.inr wait)]
    simp [LocalWord.fp,entry.isLt]
  exact ⟨z,⟨init,l,by rw [Exec.In,home]; exact inWord,inWord⟩,reaches ha fence init (home.trans fp.symm) obj path atY po readY
    (acc.returns D.cert ha wait).choose_spec.plain mem next,strong,proxy,
    cta.trans here.symm⟩

/-!
## Placement on any selected path

For a projection of a shorter prefix, account for initialization
independently. A whole-tape projection obtains both inputs itself.
-/

section

variable {h : Blocks s d ℓ v finish}
  {win : Nat → Nat → Fin 32}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {tr : Fin ℓ.nctas → Script a}

omit [DecidableEq R] in
theorem Selected.starts {limit}
    (selectedRun : h.Selected a use win tape G name limit f tr) (j : Fin ℓ.nctas)
    (r i : Nat) (hr : r < s.crew.roles) (hi : i < s.crew.size r) :
    f.Starts (h.thread j r i) use ((s.crew.lane r i (i == wins (ℓ := ℓ) win j r)).first a s.sketch.start).2.2 := by
  obtain ⟨entered,_,_,_,raw,_⟩ := selectedRun
  let t := h.thread j r i
  obtain ⟨ps,seg,head⟩ := entered t
  obtain ⟨eqr,eqi⟩ := h.coords j hr hi
  unfold Report.Starts
  rw [raw t _ seg]
  unfold Crew.memberAt at head
  rw [show t.2.val/32 = _ from eqr,show t.2.val%32 = _ from eqi] at head
  exact head

structure Recorded (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (v : String) (mode : LocalWord → Mode) (limit : Fin ℓ.nctas × Fin ℓ.nthreads → Nat) : Prop where
  seeds : Initializers (ℓ := ℓ) G v mode
  reads : CutReads G limit

theorem Selected.whole
    (sel : h.Selected a use win tape G name (fun t => (runs t).length) f tr)
    (B : Exec.Protocol.Prefix (ℓ.prog d) runs G) (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (setup : Startup s.crew s.sketch.start a entry m offsets) :
    Recorded (ℓ := ℓ) G v a.mode (fun t => (runs t).length) := by
  obtain ⟨_,hf,limit,placed,_⟩ := id sel
  exact ⟨h.initializers B inj hn hf (congrFun limit) placed win setup.toPrepared sel.starts,CutReads.full B.events⟩

theorem Selected.projects {stop}
    (selectedRun : h.Selected a use win tape G name stop f tr)
    (scope : Recorded (ℓ := ℓ) G v a.mode stop)
    (hr : (ℓ.prog d).Runs runs) (B : Exec.Protocol.Prefix (ℓ.prog d) runs G) (ha : G.Admitted)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (setup : Startup s.crew s.sketch.start a entry m offsets)
    (reserve : ∀ (j : Fin ℓ.nctas) b, b ∈ offsets → Reserved G (LocalWord.fp v j (.mb b)))
    (fence : Fenced G entry) (j : Fin ℓ.nctas) :
    let marks t := (f.marks t).filter (selected use ∘ Prod.snd)
    let chart := f.chart marks name (h.thread j) (wins (ℓ := ℓ) win j)
    let code := (tr j).trace.map Stamp.toPacket
    let layout := chart.layout s.crew code G
    layout.Projects a.mode (tr j).trace G := by
  intro marks chart code layout
  obtain ⟨_,hf,limit,placed,_,_,accounts,loc⟩ := id selectedRun
  obtain ⟨begins,reads,indexed,acc⟩ := accounts j
  refine ⟨acc,?_⟩
  intro w active
  have k := loc.retained (j := j) (w := w) active
  have inRange : w.listed a.mode offsets := by
    rcases active with ⟨_,⟨_,_,x,hx,rfl,_⟩ | ⟨_,x,hx,rfl,_⟩⟩ <;>
      exact setup.listed _ (tr j).path _ (List.mem_map_of_mem hx)
  cases w with
  | mb b =>
    have listed : b ∈ offsets := of_decide_eq_true inRange
    obtain ⟨_,_,_,_,_,_,aligned,_⟩ := setup.owner reads.winner (setup.covers b listed)
    have byte : Loc.byte v (some (j,none)) b ∈ LocalWord.fp v j (.mb b) := by
      simp [LocalWord.fp,aligned]
    obtain ⟨e,he⟩ := active
    have hit : G.In e (Loc.byte v (some (j,none)) b) := by
      rw [Exec.In,loc.atWord (j := j) he]
      exact byte
    obtain ⟨z,word,_⟩ := h.founded hr B ha inj hn hf (limit.symm ▸ scope.reads) scope.seeds placed win tr setup setup.named fence j b
      listed (reserve j b listed) (selectedRun.starts j) begins reads indexed acc loc k
      ⟨_,_,hit,byte,.inl (acc.read indexed.cert ha he)⟩
    exact ⟨z,word⟩
  | bar b =>
    obtain ⟨lt,mode⟩ : b < 16 ∧ (a.mode (.bar b)).named := by simpa [LocalWord.listed] using inRange
    exact loc.bar (b := ⟨b,lt⟩) (j := j) B hr h.unpaired k mode (acc.arrives indexed.cert)

end

end Lachesis.Flow.Barriers.Blocks

/-!
## The opening edge on a guided path

The first cut is fixed. The remaining cuts may depend on data, but
cannot run another initialization on any lane.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Front

variable {Q : Type} [DecidableEq Q] {g : Schedule Q LocalWord Nat}
  {q : Q} {cs : List Q} {l : Lane Q} {states : List Q} {w : LocalWord}

private theorem later (early : g.starts states w)
    (plain : ∀ q, q ≠ g.start → ∀ ps, l.insertInits q ps = ps)
    (here : q ∈ states) (ne : q ≠ g.start)
    (path : (q :: cs).IsChain fun i j => j ∈ (g.out i).map Prod.snd) :
    signals (l.operands g q cs) = l.operands g q cs := by
  simp only [Schedule.starts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at early
  induction cs generalizing q with
  | nil => rfl
  | cons r cs ih =>
    obtain ⟨edge,rest⟩ := List.isChain_cons_cons.mp path
    obtain ⟨mem,hne⟩ := (early.2 _ here _ (g.chosen edge)).1
    rw [Lane.operands,plain _ ne,show ∀ x y, signals (x ++ y) = signals x ++ signals y from
      fun x y => List.filter_append _ _,Lane.projected,ih mem hne rest]

theorem Lane.header (early : g.starts states w)
    (one : (g.out g.start).length = 1)
    (plain : ∀ q, q ≠ g.start → ∀ ps, l.insertInits q ps = ps)
    (ne : cs ≠ [])
    (path : (g.start :: cs).IsChain fun i j => j ∈ (g.out i).map Prod.snd) :
    (opening g).1 <+: g.expand g.start cs ∧
      ∃ tail, signals tail = tail ∧ l.operands g g.start cs = (l.first g g.start).2.2 ++ tail := by
  obtain _|⟨r,cs⟩ := cs
  · contradiction
  obtain ⟨edge,rest⟩ := List.isChain_cons_cons.mp path
  have hp := g.chosen edge
  have start : (opening g).1 = g.between g.start r := by
    unfold opening
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp one
    rw [hx] at hp ⊢
    rw [← List.mem_singleton.mp hp]
    rfl
  have once := early
  simp only [Schedule.starts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at once
  obtain ⟨here,hne⟩ := (once.2 _ once.1 _ hp).1
  refine ⟨⟨_,by rw [Schedule.expand,start]⟩,_,later early plain here hne rest,?_⟩
  simp only [Lane.operands,Lane.first,start]

variable {ℓ : KLaunch} {d : KDecoded} {v : String} {finish : Q}
  {s : Description Q} {entry : BarId} {m : Nat} {offsets : List Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {limit : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {win : Nat → Nat → Fin 32}
  {cuts : Fin ℓ.nctas × Fin ℓ.nthreads → List Q}

theorem Blocks.header (h : Blocks s d ℓ v finish) (ready : s.Evidence d g)
    (setup : Startup s.crew s.sketch.start g entry m offsets)
    (one : (s.sketch.next s.sketch.start).length = 1)
    (plain : ∀ r i b q, q ≠ s.sketch.start → ∀ ps, (s.crew.lane r i b).insertInits q ps = ps)
    (route : Blocks.Follows s g finish win tape limit cuts)
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) :
    (opening g).1 <+: g.expand g.start (cuts t) ∧
    Factor.Entered (s.crew.memberAt (ℓ := ℓ) win t) s.sketch.start g (fun _ => true)
      (tape t) (untilLive (tape t) (limit t)) := by
  have nonempty : cuts t ≠ [] := by
    intro nil
    obtain ⟨_,_,_,_,_,start,last⟩ := h.entry win t
    have he := route.last t
    rw [nil,show ([] : List Q).getLastD g.start = g.start from rfl,ready.start] at he
    rw [← he,start] at last
    contradiction
  have seen : s.sketch.Reaches g.start := ready.start.symm ▸ Sketch.Reaches.start
  have head : (g.out g.start).length = 1 := by
    rw [← List.length_map (f := Prod.snd),ready.controls _ seen,ready.start,one]
  obtain ⟨_,early⟩ := setup.first
  obtain ⟨front,ys,tail,body⟩ := Lane.header (l := s.crew.memberAt (ℓ := ℓ) win t)
    early head (fun _ hq => plain _ _ _ _ (ready.start ▸ hq)) nonempty
    (ready.visits seen (route.path t))
  obtain ⟨ps,seg,begins⟩ := (h.lane ready route t).2.1
  refine ⟨front,ps,seg,ys,tail,?_⟩
  have all : selected (fun _ => true) = fun _ => true := by
    funext p
    cases p <;> rfl
  rw [body,ready.start] at begins
  simpa [all] using begins

end Lachesis.Flow.Barriers

/-!
## One path per block when the branch decisions are known

Use the same opening proof and placement as on an independent stream.
The projection now accounts for every contribution. A lane that
actually exited has exhausted its projection.
-/

namespace Lachesis.Flow.Barriers.Blocks

open Exec.Protocol Prog Front

variable {Q E : Type} [DecidableEq Q] {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {g : Schedule Q LocalWord Nat} {v : String} {finish : Q}
  {entry : BarId} {m : Nat} {offsets : List Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {limit : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {win : Nat → Nat → Fin 32}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {cuts : Fin ℓ.nctas → List Q}

def Complete (h : Blocks s d ℓ v finish) (g : Schedule Q LocalWord Nat)
    (win : Nat → Nat → Fin 32)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc)
    (limit : Fin ℓ.nctas × Fin ℓ.nthreads → Nat)
    (f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc) (code : Fin ℓ.nctas → EventList) : Prop :=
  let chart j := f.chart f.marks name (h.thread j) (wins (ℓ := ℓ) win j)
  (∀ j, g.Path g.start (code j)) ∧
  (∀ j, (chart j).Reads s.crew (code j) runs G) ∧
  (∀ a, G.mbUpdate a → ∃ j, (chart j).supplies s.crew a) ∧
  (∀ t, Exited ((ℓ.prog d).env t) ((tape t).st (untilLive (tape t) (limit t))) →
    (f.marks t).map Prod.snd =
      (code t.1).flatMap (s.crew.portion (wins (ℓ := ℓ) win t.1) (t.2.val/32) (t.2.val%32))) ∧
  ∀ tr : Fin ℓ.nctas → Script g, (∀ j, (tr j).trace.map Stamp.toPacket = code j) →
    h.Selected g (fun _ => true) win tape G name limit f tr

theorem marks_all (f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc) :
    (fun t => (f.marks t).filter (selected (fun _ => true) ∘ Prod.snd)) = f.marks := by
  have keep : (selected (fun _ => true) ∘ Prod.snd : Nat × Pulse → Bool) = fun _ => true := by
    ext p
    obtain ⟨_,_|_|_⟩ := p <;> rfl
  simp [keep]

theorem guided (h : Blocks s d ℓ v finish) (ready : s.Evidence d g)
    (setup : Startup s.crew s.sketch.start g entry m offsets)
    (one : (s.sketch.next s.sketch.start).length = 1)
    (plain : ∀ r i b q, q ≠ s.sketch.start → ∀ ps, (s.crew.lane r i b).insertInits q ps = ps)
    (B : Exec.Protocol.Prefix (ℓ.prog d) runs G) (ha : G.Admitted)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (enough : Includes (runs := runs) G name limit)
    (follow : Follows s g finish win tape limit (fun t => cuts t.1)) :
    ∃ f, h.Complete g win tape G name limit f (fun j => g.expand g.start (cuts j)) := by
  let code j := g.expand g.start (cuts j)
  obtain ⟨f,valid,cut,word,raw,marks,reads,cover,located⟩ :=
    h.project (tape := tape) ready B ha inj hn enough (fun _ => true) code follow.stop follow.sizes
      (fun t => by
        obtain ⟨obs,⟨ps,seg,_⟩,_⟩ := h.lane ready follow t
        exact ⟨⟨ps,seg⟩,obs.select (by simp [code])⟩)
  rw [marks_all] at reads cover located
  have paths (j) : g.Path g.start (code j) :=
    g.expand_path (ready.visits (ready.start.symm ▸ Sketch.Reaches.start)
      (follow.path (j,⟨0,h.positive⟩)))
  have head := h.header ready setup one plain follow
  refine ⟨f,paths,reads,cover (fun _ => rfl),?_,?_⟩
  · intro t hx
    rw [marks]
    exact (h.lane ready follow t).2.2 hx
  intro tr label
  refine ⟨fun t => (head t).2,valid,cut,word,raw,marks,?_⟩
  rw [marks_all,show (fun j => (tr j).trace.map Stamp.toPacket) = code from funext label]
  have idx j := ready.indexed (paths j) (label j) (tr j).checked (reads j).winner
  exact ⟨fun j => ⟨(head (j,⟨0,h.positive⟩)).1,reads j,idx j,Chart.accounts (reads j) (idx j) B.events ready.valid⟩,
    located _ (fun j => (tr j).trace) idx (fun _ _ _ => rfl)⟩

end Lachesis.Flow.Barriers.Blocks
