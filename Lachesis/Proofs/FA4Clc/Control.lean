import Proofs.FA4Clc.Steer.Answer

/-!
# Where control instructions can access memory

The phase report locates every initialization, test and update on the
same words as the checked schedule. The cancellation record adds one
response write. A step independent of the address windows can only
touch the named barriers and group resources of the issuing CTA.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol Prog

namespace Account

variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {n : Nat} {r : StepOut Loc}

/-! ## Every observed operand belongs to the protected set -/

private def word : Pulse → LocalWord
  | .init b _ => .mb b
  | .wait w _ | .post w _ => w

private theorem in_packet {c : Crew Cut} {w : Nat → Nat} {a i : Nat} {p : Pulse}
    {z : Packet LocalWord Nat} (mem : p ∈ c.portion w a i z) : word p = z.word := by
  simp only [Crew.portion,project,List.flatMap_cons,List.flatMap_nil,List.append_nil] at mem
  split at mem
  · contradiction
  split at mem
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
    rfl
  obtain rfl := List.mem_singleton.mp mem
  rfl

private theorem seeded {b v i : Nat} {won : Bool} {xs : List Pulse}
    (no : signals xs = xs) (mem : .init b v ∈ seed won i .boot xs) : b ∈ shared := by
  have miss : .init b v ∉ xs := by
    intro hit
    rw [← no] at hit
    exact Bool.false_ne_true (List.mem_filter.mp hit).2
  unfold seed at mem
  split at mem
  · rcases List.mem_append.mp mem with old|more
    · obtain ⟨j,hj,eq⟩ := List.mem_map.mp old
      cases (Pulse.init.inj eq).1
      exact List.mem_append_left _ hj
    simp only [List.mem_append,or_assoc] at more
    rcases more with before|clc|after
    · exact (miss (List.mem_of_mem_take before)).elim
    · have bound : b ∈ counters := by
        rcases List.mem_cons.mp clc with one|two
        · rw [(Pulse.init.inj one).1]; exact List.mem_cons_self
        rw [(Pulse.init.inj (List.mem_singleton.mp two)).1]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      exact List.mem_append_right _ bound
    exact (miss (List.mem_of_mem_drop after)).elim
  contradiction

variable (A : Account g G name tape (fun t => (runs t).length)) (checked : Checked d g)

include A checked in
private theorem bounded :
    ∃ f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc, f.Valid runs name G ∧
      f.limit = (fun t => (runs t).length) ∧
      (∀ t, f.atWord t = LocalWord.fp "__dynamic_shmem__0" t.1) ∧
      ∀ {t n}, n < f.limit t → ∀ {p}, p ∈ f.pulses t n → ∀ b, word p = .mb b → b ∈ shared := by
  obtain ⟨h,win,v,_,f,_,_,_,_,all⟩ := A.plan
  obtain ⟨paths,reads,_,_,select⟩ := all
  obtain ⟨_,accepted⟩ := checked.ready.phases
  obtain ⟨tr,label⟩ := g.scripts checked.ready.valid accepted paths
  have sel := select tr label
  obtain ⟨_,hf,limit,here,_⟩ := id sel
  refine ⟨f,hf,limit,here,?_⟩
  intro t n lt p mem b eq
  obtain ⟨j,a,i,ha,hi,rfl⟩ := h.cover t
  by_cases init : ∃ k, p = .init b k
  · obtain ⟨k,rfl⟩ := init
    let lane := description.crew.lane a i (i == Blocks.wins (ℓ := ℓ) win j a)
    exact seeded (i := 32*a+i) (won := i == Blocks.wins (ℓ := ℓ) win j a)
      (Lane.projected (l := lane) (opening g).1) ((sel.starts j a i ha hi).has lt mem)
  have mark : (n,p) ∈ f.marks (h.thread j a i) := by
    refine Report.mem.mpr ⟨lt,List.mem_filter.mpr ⟨mem,?_⟩⟩
    cases p with
    | init z k =>
      obtain rfl := LocalWord.mb.inj eq
      exact (init ⟨k,rfl⟩).elim
    | _ => rfl
  obtain ⟨m,pos⟩ := List.mem_iff_getElem?.mp mark
  have seen := (reads j).lane ha hi
  obtain ⟨z,hz,inside⟩ := List.mem_flatMap.mp (List.mem_of_getElem? (seen.get pos))
  have listed := checked.opening.listed _ (paths j) _ hz
  rw [← in_packet inside,eq] at listed
  exact of_decide_eq_true listed

include A checked in
/-- This applies also to the completion of an input transfer. -/
theorem update (he : (ℓ.prog d).Executes runs G) (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    {e l} (up : G.mbUpdate e) (hit : G.In e l) : control ℓ l := by
  obtain ⟨f,hf,limit,here,listed⟩ := A.bounded checked
  have cut : CutReads G f.limit := by rw [limit]; exact CutReads.full he.upTo
  obtain ⟨t,n,w,p,mark,fp,_,_,_,form⟩ := Report.access hf hn inj cut (.inl up)
  rw [Exec.In,fp,here] at hit
  refine ⟨t.1,.inr ⟨w,hit,?_⟩⟩
  obtain ⟨lt,mem⟩ := Report.mem.mp mark
  have known := listed lt (List.mem_filter.mp mem).1
  rcases form with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact known

private def Observations (ℓ : KLaunch) (r : StepOut Loc) : Prop :=
  ∃ place ps z v, Emits r place ps z v ∧
    ∀ p ∈ ps, ∀ l ∈ place (word p), control ℓ l ∨ groupStorage l

include A checked in
private theorem observations (atN : (runs t)[n]? = some r) : Observations ℓ r := by
  obtain ⟨f,hf,limit,here,listed⟩ := A.bounded checked
  have lt : n < f.limit t := by rw [limit]; exact (List.getElem?_eq_some_iff.mp atN).1
  refine ⟨_,_,_,_,hf.emits _ _ _ atN lt,?_⟩
  intro p mem l hit
  rw [here] at hit
  exact .inl ⟨t.1,.inr ⟨_,hit,listed lt mem⟩⟩

private def Confined (ℓ : KLaunch) (r : StepOut Loc) : Prop :=
  (∀ xs ∈ r.own, ∀ a : Access Loc Empty .thread, .acc a ∈ xs →
    ∀ l ∈ a.fp, control ℓ l ∨ groupStorage l) ∧
  ∀ xs ∈ r.unit, ∀ a ∈ xs, ∀ l ∈ a.fp, control ℓ l ∨ groupStorage l

section Steps

variable {e : Env Nat Loc} {s s' : State} {i : Instr Nat}

private theorem initialization {a k} (obs : Observations ℓ r)
    (take : Took e s (.mbInit a k) r s') : Confined ℓ r := by
  obtain ⟨⟨⟩,step⟩ := take
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,fp,_,_,_,c,_,rfl,_⟩ := step
  obtain ⟨place,ps,z,v,em,known⟩ := obs
  obtain ⟨b,mark⟩ := em.fresh (k := 0) (j := 0) (fp := fp) (c := c) rfl
  obtain ⟨_,_,eq⟩ := em.initializes _ _ mark
  rw [eq]
  simpa [Confined,word] using known _ mark

private theorem arrival {sem sp dst a k tx} (obs : Observations ℓ r)
    (take : Took e s (.arrive sem sp dst a k tx) r s') : Confined ℓ r := by
  obtain ⟨⟨v,_⟩,step⟩ := take
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,fp,_,_,_,c,_,x,_,rfl,_⟩ := step
  obtain ⟨place,ps,z,y,em,known⟩ := obs
  obtain ⟨rfl,w,mark⟩ := em.own (k := 0) (j := 0) (fp := fp) (s := sem)
    (u := .mb c.val (x%2^32 : Nat)) (b := some .ret) (y := v) rfl trivial
  cases em.sends _ _ mark with
  | own hit _ =>
    have eq := (Access.mk.inj (Ev.acc.inj (Option.some.inj hit))).1
    rw [eq]
    simpa [Confined,word] using known _ mark

private theorem parity {o sc dst a ph q body p pos hint} (obs : Observations ℓ r)
    (take : Took e s (.waitLoop o sc dst a ph q body p pos hint) r s') : Confined ℓ r := by
  obtain ⟨⟨v,w⟩,step⟩ := take
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,fp,_,_,_,_,_,_,_,x,_,rfl,_⟩ := step
  obtain ⟨place,ps,z,y,em,known⟩ := obs
  obtain ⟨j,mark,eq,_⟩ := em.probes (k := 0) (j := 0) (fp := fp)
    (s := .strong .relaxed sc) (bit := ph.odd x) (y := v) rfl
  rw [eq]
  simpa [Confined,word] using known _ mark

private theorem completion {a} (obs : Observations ℓ r)
    (take : Took e s (.commit a none) r s') : Confined ℓ r := by
  obtain ⟨ws,step⟩ := take
  simp only [Instr.step,Option.bind_eq_bind,Option.mapM_none,Option.bind_some,Option.pure_def,
    Env.dests_none,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,⟨⟩,hw,_,hu,rfl,_⟩ := step
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show ws.length = 1 from (Option.guard_eq_some' _).mp hw)
  simp only [List.zip_cons_cons,List.zip_nil_left,List.mapM_cons,List.mapM_nil,Option.bind_some,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hu
  obtain ⟨_,⟨fp,_,rfl⟩,_,rfl,rfl⟩ := hu
  obtain ⟨place,ps,z,y,em,known⟩ := obs
  obtain ⟨rfl,w,mark⟩ := em.unit (i := 0) (j := 0) (fp := fp)
    (s := .strong (.relaxed,.release) .cluster) (u := .mb 1 0) (b := none) (y := v) rfl trivial
  cases em.sends _ _ mark with
  | signal _ hit =>
    have eq := (Access.mk.inj (Option.some.inj hit)).1
    rw [eq]
    simpa [Confined,word,Access.signal] using known _ mark

/-! ## Steps without an address window -/

/-- A step unchanged with every address window unavailable and no
distinct cluster round can only use its CTA's implicit resources. -/
private def fixed (e : Env Nat Loc) : Env Nat Loc :=
  { e with locate := fun _ _ _ => none, round := fun _ => e.meet 0 }

private theorem implicit_only (unpaired : d.paired = false)
    (take : Took ((ℓ.prog d).env t) s i r s')
    (same : ∀ c, Instr.step (fixed ((ℓ.prog d).env t)) s i c =
        Instr.step ((ℓ.prog d).env t) s i c) : Confined ℓ r := by
  obtain ⟨c,take⟩ := take
  have footprint := Warp.instr_fp (env := fixed ((ℓ.prog d).env t))
    ((same c).trans take)
  have place {l : Loc} {wr : Bool} (h : Warp.Placed (fixed ((ℓ.prog d).env t)) i wr l) :
      control ℓ l ∨ groupStorage l := by
    rcases h with ⟨_,_,_,eq,_⟩|⟨b,rfl⟩|⟨_,rfl⟩|eq|eq|⟨_,hit,_⟩
    rotate_right
    · cases hit.symm.trans (Warp.env_pair unpaired t)
    · cases eq
    · refine .inl ⟨t.1,.inr ⟨.bar b.val,?_,by intro b h; cases h⟩⟩
      change Loc.bar t.1 b ∈ LocalWord.fp "__dynamic_shmem__0" t.1 (.bar b.val)
      simp [LocalWord.fp,b.isLt]
    · exact .inr (.inl rfl)
    · change some (Loc.alloc t.1) = some l at eq
      cases eq
      exact .inr (.inl rfl)
    change some (Loc.wg t.1 (t.2.val / wgThreads)) = some l at eq
    cases eq
    exact .inr (.inl rfl)
  refine ⟨?_,fun xs hx a ha l hl => place (footprint.1 xs hx a ha l hl)⟩
  intro xs hx a ha l hl
  by_contra miss
  obtain ⟨k,atK⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨_,_,_,_,_,_,eq,_⟩ := footprint.meetAt (x := l) (k := k) (j := j) (b := a)
    (fun _ pl => miss (place pl)) (by rw [atK]; exact atJ) hl
  subst l
  exact miss (.inr (.inl rfl))

end Steps

/-! ## Cancellation and response records -/

variable (hd : decodeKernelText text = .ok d) (hr : (ℓ.prog d).Runs runs)
  {mask : Guard Nat} {i : Instr Nat}

include A hd hr in
private theorem scanned :
    response.Scanned 1024 (tape t) ∧ Mailbox.tests d.body := by
  obtain ⟨h,win,_,_,_,el,_⟩ := A.plan
  obtain ⟨_,_,_,_,_,_,_,area,_⟩ := identified hd
  exact ⟨area.atLane (t := t) h hr tape el
    (w := t.2.val%32 == (win t.1 (t.2.val/32)).val) rfl,area.tests⟩

include A hd hr in
private theorem cancellation {addr mb cm}
    (atN : (runs t)[n]? = some r)
    (line : d.body[((tape t).st n).pc]? = some (mask,.tryCancel addr mb cm)) :
    Confined ℓ r := by
  obtain ⟨h,win,_⟩ := A.plan
  obtain ⟨ok,tests⟩ := A.scanned (t := t) hd hr
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp tests).2 _
    (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  obtain ⟨rfl,rfl⟩ : mask = none ∧ cm = true := by simpa using check
  obtain ⟨_,_,record⟩ := Mailbox.issue (win := win) h ok
    (List.getElem?_eq_some_iff.mp atN).1 line
  cases atN.symm.trans record
  refine ⟨by simp,?_⟩
  intro xs hx a ha l hl
  obtain rfl := List.mem_singleton.mp hx
  rcases List.mem_cons.mp ha with rfl|rest
  · exact .inl ⟨t.1,.inl hl⟩
  obtain rfl := List.mem_singleton.mp rest
  refine .inl ⟨t.1,.inr ⟨.mb 2336,hl,?_⟩⟩
  intro b eq
  cases eq
  exact List.mem_append_right _ List.mem_cons_self

/-! ## Coverage of the remaining instructions -/

def direct (i : Instr Nat) := i matches .cpBulk .. | .mma .. | .tcLd .. | .tcSt .. |
  .ld .. | .st .. | .stmatrix .. | .alloc .. | .dealloc ..

set_option maxHeartbeats 1500000 in
include A checked hd hr in
/-- All remaining accesses of either performer use a protected control
word, a response byte, or an implicit group resource. -/
theorem controlStep {l : Loc} (atN : (runs t)[n]? = some r)
    (line : d.body[((tape t).st n).pc]? = some (mask,i))
    (other : direct i = false)
    (hit : ¬Misses r l) : control ℓ l ∨ groupStorage l := by
  suffices both : Confined ℓ r by
    by_contra miss
    apply hit
    constructor
    · intro k j x pos mem
      obtain ⟨xs,hx,ha⟩ := Warp.bind_getElem_mem pos
      exact miss (both.1 xs (List.mem_of_getElem? hx) x (List.mem_of_getElem? ha) l mem)
    intro k j x pos mem
    obtain ⟨xs,hx,ha⟩ := Warp.bind_getElem_mem pos
    exact miss (both.2 xs (List.mem_of_getElem? hx) x (List.mem_of_getElem? ha) l mem)
  have hv := (tape t).step atN
  simp only [Valid,Warp.env_code,line] at hv
  rcases post_of_step hv with ⟨_,take⟩|⟨_,rfl,_⟩
  swap
  · simp [Confined]
  have obs := A.observations checked atN
  have single := (single_of hd).2
  obtain ⟨u,hu⟩ := checked.ready.supports (List.mem_of_getElem? line)
  unfold uses at hu
  split at hu
  case' h_10 =>
    obtain ⟨p,he,_⟩ := Option.bind_eq_some_iff.mp hu
    fun_cases port i <;> simp only [port] at he
    all_goals try split at he
    all_goals cases he
  case' h_4 fld => cases fld
  all_goals try exact (Bool.false_ne_true other.symm).elim
  all_goals first
    | exact A.cancellation hd hr atN line
    | exact initialization obs take
    | exact arrival obs take
    | exact parity obs take
    | exact completion obs take
    | exact implicit_only single take (fun _ => rfl)
    | (obtain ⟨_,hs⟩ := take
       simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
         Prod.mk.injEq] at hs
       obtain ⟨_,_,_,_,rfl,_⟩ := hs
       simp [Confined])

end Account
end Lachesis.FA4Clc.Proof
