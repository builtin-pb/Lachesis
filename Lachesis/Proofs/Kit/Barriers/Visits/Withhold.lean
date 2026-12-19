import Proofs.Kit.Barriers.Visits.Room

/-! # A pending acquire excludes a later completed meeting in every peer -/

namespace Lachesis.Flow.Barriers

open Prog Front Warp

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {C : Cert} {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j k m : Nat} {x : Ev Loc} {b : E}

open Exec.Protocol

variable {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}}
  {name : {e // D e} → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}

section

variable {bit : Bool} {a : Permissions} {open_ prior : Std.HashSet Nat}

theorem Aligned.held (A : Aligned G D C tape stop) (hw : ℓ.nthreads % 32 = 0)
    (hp : G.RestrictsTo D H) (adm : H.Admitted)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((H.ev e).mapE name))
    (hb : G.WaitsAt D b) (ev : G.ev b = .own t (t,i) m x)
    (acq : G.acq b) (single : ∀ {g v}, d.body[((tape t).st i).pc]? = some (g,v) → v.mask.isSome → False)
    (cta : u.1 = t.1) (warp : u.2.val/32 = t.2.val/32)
    (count : ((tape t).st i).meets ≤ ((tape u).st j).meets)
    {z : Instr Nat} (line : d.body[((tape u).st j).pc]? = some (none,z)) (mask : z.mask.isSome)
    (lt : j < k) (need : Needed H name u k) (bound : k < (runs u).length) : False := by
  classical
  obtain ⟨l,s,v,read⟩ := rendezvous_wait (tape u) A.unpaired hw (lt_of_le_of_lt lt bound) line mask
  obtain ⟨q,hit⟩ := A.full.own_event read
  have done := need.prior A.runs_ok A.full A.hang hp hn hit lt
  have B := Exec.Protocol.Prefix.stall A.full A.hang hp
  obtain ⟨_,_,_,a,⟨n,k',sm,v',arrive,p,o,y,atN⟩,_⟩ :=
    joined A.unpaired hw A.runs_ok.later B.events (covered_restrict A.full A.hang.2.1 hp) adm (hp.own (x := ⟨q,done⟩) hit)
      (u := t) (congrArg Fin.val cta.symm) warp.symm
  have le := count_after (tape t) (A.full.upTo.own_lt ev) single (visit atN) count
  exact hb.1 (A.hang.2.1 b a a.property
    (.inl ⟨.inl hb.2.1,A.full.upTo.order ev (hp.own_iff.mp arrive) (.inl le),.inl acq⟩))

end

/-!
## Between a stalled parity wait and a peer's later post

A post missed by the waiting lane must lie beyond an unconditional
rendezvous or be incapable of supplying the final seat. These are
sufficient conditions on any role's packets.
-/

section

variable {a : Permissions} {open_ prior : Std.HashSet Nat}

variable {Q : Type} {v : String} {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {code : EventList} {win : Nat → Nat} {r l : Nat} {crew : Crew Q} {c : Fin ℓ.nctas}
  {offsets : List Nat} {mode : LocalWord → Mode} {T : List (Stamp LocalWord Nat)}

/-- The release conditions exclude every possible sparse last send. -/
def Permissions.Excludes (a : Permissions) (crew : Crew Q) (code : EventList) :=
  ∀ p ∈ code, NeedsMeeting code p → ∀ i, i < crew.size p.role → ∀ w,
    (crew.localPulses p w i).length = 0 → ∀ n u, 0 < n →
    p.action = .send n u → a.permitted p.word u = false

private theorem contributes {p : Packet LocalWord Nat} {n u}
    (checked : Stamp.Checked mode T) (same : T.map Stamp.toPacket = code)
    (mem : p ∈ code) (pos : 0 < n) (act : p.action = .send n u) : contribution u := by
  rw [←same] at mem
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  have hw : 0 < s.width := by simp [Stamp.width,act,pos]
  obtain ⟨_,rfl⟩ := Action.send.inj (act.symm.trans (checked.update hs (Stamp.covers.left hw)))
  exact contribution_upd ..

private theorem exists_byte {p : Packet LocalWord Nat} (word : p.word.listed mode offsets)
    (aligned : ∀ b ∈ offsets, b % 8 = 0) : ∃ l, l ∈ LocalWord.fp v c p.word := by
  cases h : p.word with
  | bar b =>
    rw [h,LocalWord.listed] at word
    have lt := of_decide_eq_true (Bool.and_eq_true_iff.mp word).1
    simp only [LocalWord.fp,dite_eq_left lt]
    exact ⟨_,List.mem_singleton_self _⟩
  | mb b =>
    rw [h,LocalWord.listed] at word
    rw [LocalWord.fp,ite_eq_left (aligned _ (of_decide_eq_true word))]
    exact ⟨_,List.mem_map.mpr ⟨0,by decide,rfl⟩⟩

theorem Aligned.withheld (A : Aligned G D C tape stop) (hw : ℓ.nthreads % 32 = 0)
    (hp : G.RestrictsTo D H) (adm : H.Admitted)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((H.ev e).mapE name))
    (hf : f.Valid runs name H) (here : ∀ t, f.atWord t = LocalWord.fp v t.1)
    (marks : ∃ inp ∈ a.inputs, ∃ n, f.marks u = contacts (tape u) inp 0 n)
    (closed : crossing.closed d.body open_) (passes : (a.watch open_ prior).Passes tape)
    (sites : WaitSites C tape G stop)
    (checked : Stamp.Checked mode T) (same : T.map Stamp.toPacket = code)
    (listed : ∀ p ∈ code, p.word.listed mode offsets) (aligned : ∀ b ∈ offsets, b % 8 = 0)
    (exclude : a.Excludes crew code) (hl : l < crew.size r)
    (hb : G.WaitsAt D b) (phase : AtPhase G t i b)
    (cta : u.1 = t.1) (warp : u.2.val/32 = t.2.val/32) (pair : PairsAt C tape stop t u i j) :
    Held G H crew code win (LocalWord.fp v c) r l b u j := by
  rintro bit ⟨_,_,_,_,_,_,ev'⟩ p mem rfl needed absent n up pos act k e before src fp update
  obtain ⟨m,_,_,_,_,ev,test⟩ := phase
  cases ev.symm.trans ev'
  obtain ⟨cv,stage,g,z,line,_,_,kind⟩ := sites pair.1 ev test
  have one := stage bit rfl
  rw [one] at kind
  obtain ⟨pc,count,_⟩ := A.match_.matched cta.symm warp.symm pair.1 pair.2.1 cv pair.2.2.symm
  have single : ∀ {g' z'}, d.body[((tape t).st i).pc]? = some (g',z') → z'.mask.isSome → False := by
    intro g' z' atI mask
    cases line.symm.trans atI
    cases kind
    contradiction
  have trigger : crossing.start (g,z) := by cases kind; rfl
  rw [pc] at line
  obtain ⟨need,mark⟩ := Report.sentAt hf here hn (contributes checked same mem pos act)
    (exists_byte (listed _ mem) aligned) src fp update
  have bound := (Report.mem.mp mark).1.trans_le (hf.bound _)
  obtain ⟨inp,use,_,atK⟩ := marks
  rw [atK] at mark
  have clear : ((tape u).st k).pc ∉ open_ := by
    intro exposed
    have allow := Permissions.sent passes use bound mark exposed
    rw [exclude _ mem needed _ hl _ absent _ _ pos act] at allow
    contradiction
  obtain ⟨j',⟨g',z'⟩,after,lt,atJ,cut⟩ := Since.between closed (tape u) before bound line trigger clear
  obtain ⟨none,mask⟩ := Bool.and_eq_true_iff.mp cut
  obtain rfl := Option.isNone_iff_eq_none.mp none
  have acq : G.acq b := by rw [Exec.acq,ev]; simp [Exec.acc?,ev,Op.acq]
  exact A.held hw hp adm hn hb ev acq single cta warp
    (le_of_eq count |>.trans ((tape u).count_le after.le (lt.trans bound))) atJ mask lt need bound

end

/-!
## A meeting answers at the first pending visit

Use the same position for the ordinary arrivals and the grant.
Only a later wait needs the performing peer's actual grant record.
-/

section

variable {a : Permissions} {open_ prior : Std.HashSet Nat}

variable {issuer : Nat}

theorem only_grant {z : Instr Nat} (ok : objectWaits z) (late : laterCount z) :
    ∃ x y, z = .alloc x y := by
  cases z <;> first | contradiction | exact ⟨_,_,rfl⟩

theorem Aligned.rendezvous (A : Aligned G D C tape stop)
    (hw : ℓ.nthreads % 32 = 0) (plain : d.body.all fun x => objectWaits x.2)
    (unfenced : ∀ g a b, (g, Instr.cpFenceProxy a b) ∉ d.body) (checked : Meetings C d) (control : Allocations issuer tape)
    (hp : G.RestrictsTo D H) (adm : H.Admitted)
    (hb : G.WaitsAt D b) (ev : G.ev b = .own t (t,i) k x)
    (hit : G.In b (.meet t.1 (t.2.val/32) m))
    (early : Earliest G D (positions C tape) (InWarp (ℓ := ℓ) t.1 (t.2.val/32)) (positions C tape t i) k) :
    G.AnswersLast H b := by
  refine meeting A.unpaired hw lt_trichotomy (ordered C tape) A.runs_ok A.full A.hang unfenced hp adm hb ev hit early
    (tape t) (fun _ cta _ => A.endAt ev cta)
    (fun meet _ cta warp => A.peer checked hb ev early meet cta warp) ?_
  intro p r sm n v g z atI stage line late hn visit _
  obtain ⟨x,y,rfl⟩ := only_grant (List.all_eq_true.mp plain _ (List.mem_of_getElem? line)) late
  obtain ⟨_,h,_,other,fact⟩ := stepFacts ((tape t).step atI)
  cases line.symm.trans other
  obtain ⟨r',same,_,_,offer⟩ := id visit
  cases atI.symm.trans same
  obtain ⟨_,take,_,_⟩ := fact.meet _ _ _ offer
  have go := took line take ((tape t).fault_free (A.full.upTo.own_lt ev)) ((tape t).step atI)
  have grant := (grant_of A.unpaired go).2 (.inr ⟨_,_,_,stage⟩)
  obtain ⟨later,rfl⟩ := grant.count hw stage hn
  let u : Fin ℓ.nctas × Fin ℓ.nthreads := (t.1,⟨32*(t.2.val/32),by have := t.2.isLt; omega⟩)
  have cta : u.1 = t.1 := rfl
  have warp : u.2.val/32 = t.2.val/32 := by simp [u]
  have leader := (full_leader (d := d) (t := u) hw).mpr (by simp [u])
  obtain ⟨cv,count⟩ := Aligned.meetingAt (tape := tape) checked visit
  obtain ⟨j,lt,eq⟩ := A.reaches hb ev early cv cta warp
  obtain ⟨pc,counter,bits⟩ := A.match_.matched cta.symm warp.symm (A.before hb ev) lt cv eq
  have before := lt.trans_le (A.match_.bound u)
  have atJ := List.getElem?_eq_getElem before
  have take' := (guard_eq (env' := (ℓ.prog d).env u) bits (checked line rfl).2).symm.trans take
  rw [env_code,pc] at line
  have go' := took (e := (ℓ.prog d).env u) line take' ((tape u).fault_free before) ((tape u).step atJ)
  have otherGrant := (grant_of A.unpaired go').2 (A.access ev early cta warp before eq)
  obtain ⟨w,stage'⟩ := otherGrant.arrive leader
  rw [env_meet,cta,warp,←counter,count] at stage'
  obtain ⟨a,arrival⟩ := A.full.own_event (show ownAt runs u j 5 0 = some (.acc
    ⟨[.meet t.1 (t.2.val/32) m],.rmw .weak .rendezvousArrive none w⟩) by
      rw [ownAt,atJ,Option.bind_some]; exact stage')
  exact ⟨rfl,_,_,_,_,_,_,A.extra_done hw control early later cta warp eq leader atJ otherGrant arrival,
    by decide,arrival⟩

end

/-!
## Local progress from warp alignment and the checked words

No loop counters, control sites or allocation sizes in the proof.
The client can choose a stronger permission predicate by justifying
the same exclusion for the packets actually used.
-/

section

variable {a : Permissions} {open_ prior : Std.HashSet Nat}

variable {Q : Type} [DecidableEq Q] {s : Description Q} {v : String} {finish : Q}
  {h : Blocks s d ℓ v finish} {win : Nat → Nat → Fin 32}
  {g : Schedule Q LocalWord Nat} {code : Fin ℓ.nctas → EventList}
  {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {entry : BarId} {round : Nat} {offsets : List Nat}

theorem Aligned.localProgress (A : Aligned G D C tape stop)
    (plain : d.body.all fun x => objectWaits x.2) (unfenced : ∀ g a b, (g, Instr.cpFenceProxy a b) ∉ d.body)
    (checked : Meetings C d) (guards : WaitGuards C d)
    (hp : G.RestrictsTo D H) (adm : H.Admitted)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((H.ev e).mapE name))
    (ready : s.Evidence d g)
    (setup : Startup s.crew s.sketch.start g entry round offsets)
    (aligned : ∀ b ∈ offsets, b % 8 = 0)
    (policy : a.Certified s d.body)
    (menu : ∀ t, (s.crew.memberAt (ℓ := ℓ) win t).inp ∈ a.inputs)
    (exclude : ∀ {xs}, g.Path g.start xs → a.Excludes s.crew xs)
    (acct : h.Complete g win tape H name stop f code) :
    h.Local G H win code := by
  have hw : ℓ.nthreads % 32 = 0 := by rw [h.threads]; simp
  obtain ⟨open_,prior,posts,history,watches⟩ := policy
  have pass : (a.watch open_ prior).Passes tape := watches.passes h ready A.runs_ok
  have control := Permissions.allocations pass history
  refine h.per_warp (pos := positions C tape) plain wellFounded_lt A.runs_ok A.full ?_
    (fun hb hit => control.room A.unpaired hw A.full A.hang hp adm hb hit)
    (fun hb ev hit early => A.rendezvous hw plain unfenced checked control hp adm hb ev hit early)
  intro c r i n k x b role member hb phase ev early
  obtain ⟨paths,_,_,_,all⟩ := id acct
  obtain ⟨_,ok⟩ := ready.phases
  obtain ⟨tr,same⟩ := g.scripts ready.valid ok paths
  obtain ⟨_,valid,limit,here,_,marks,_⟩ := all tr same
  have sites : WaitSites C tape G stop := Report.locations (tape := tape) A.full valid limit guards fun t => ⟨_,_,marks t⟩
  refine A.first sites role member hb phase ev early ?_
  intro j hj l pair
  exact A.withheld hw hp adm hn valid here ⟨_,menu _,_,marks _⟩ posts pass sites
    (tr c).checked (same c) (setup.listed _ (paths c)) aligned (exclude (paths c)) member
    hb phase rfl ((h.coords c role hj).1.trans (h.coords c role member).1.symm) pair

end

end Lachesis.Flow.Barriers
