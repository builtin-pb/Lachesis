import Proofs.Snapshot.Fp4Gemm.LedgerTraffic
import Proofs.Snapshot.Fp4Gemm.HandleStops
import Proofs.Snapshot.Shared.Project.Carry

/-! # Each mbarrier starts from its initialization

One elected lane of a word's CTA initializes it in its head (`seeder`, `Began.one`). Every thread passes the cluster barrier's last round
before it uses any word, and there it has seen every thread of its pair arrive (`round_seen`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol Exec
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} {e a q : E} {t s : Thread ℓ} {m m' : Nat} {c : Slot} {p : Spot} {r : StepOut Loc}
  {w : Word}

/-! ## The cluster barrier's last round -/

/-- Every thread passes the round. -/
theorem gated (t : Thread ℓ) (win : Bool) : Made t win (heading 124) ∧ Made t win (heading 125) ∧ Made t win (heading 156) :=
  ⟨(made_iff (by decide : 124 ∈ control)).mpr (.inl ⟨rfl,rfl⟩),(made_iff (by decide : 125 ∈ control)).mpr (.inl ⟨rfl,rfl⟩),
    (made_iff (by decide : 156 ∈ control)).mpr (.inl ⟨rfl,rfl⟩)⟩

theorem own_cta (v : View ℓ runs G) {k : Nat} {b : Ev Loc} (ev : G.ev e = .own t (t,m) k b) : G.ctaOf e = t.1.val := v.index.part.events.own_cta ev

/-- Events of threads of one pair are of one cluster. -/
theorem own_clu (v : View ℓ runs G) (h : Host ℓ) {k n : Nat} {b b' : Ev Loc} (he : G.ev e = .own t (t,m) k b) (hi : G.ev a = .own s (s,m') n b') (same : pair t = pair s) :
    G.cluOf e = G.cluOf a := by
  obtain ⟨_,_,_,_,_,_,cl,_⟩ := v.index.part.events
  rw [Exec.cluOf,Exec.cluOf,own_cta v he,own_cta v hi,cl]; exact h.clu_same same

/-- A thread's count of the cluster barrier's halves is its place's. -/
theorem Tale.clu (T : Tale v live wins) (le : m ≤ live t) (hc : (tape t (wins t))[m]? = some c) : ((v.run t).st m).clu = rounds (tape t (wins t)) m :=
  (T.holds le (List.getElem?_eq_some_iff.mp hc).1.le).clu

set_option maxRecDepth 100000 in
theorem arrive_lines : (program.body.zipIdx.all fun (l,p) => !(l.2 matches .cluArrive _) || [97,115,125].contains p) = true := by by_reduction

/-- The arrivals of the last round are the calls at line 125, of the cluster's threads. -/
theorem last_arrival (T : Tale v live wins) {k : Nat} (arr : G.Arrival (.cround k 2) e) : ∃ y i o x, v.name e = .own y i 2 0 ∧ i ≤ live y ∧
    (∃ c : Slot, (tape y (wins y))[i]? = some c ∧ c.spot = heading 125) ∧ ℓ.clusters.clu y.1 = k ∧
      G.ev e = .own y (y,i) 2 (.acc ⟨[.cround k 2],.rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none x⟩) := by
  obtain ⟨t,_,j,_,x,ev⟩ := arr
  have obj : G.obj e = true := by simp [Exec.obj,Exec.acc?,ev]; rfl
  obtain ⟨m,n,rfl,na,own⟩ := Prog.own_name v.index.atName ev
  have le : m ≤ live t := (T.reach.near e t m (by rw [na]; rfl)).resolve_right fun no => no.2 obj
  obtain ⟨c,r,row,hc,op,_⟩ := T.placed (by rw [na]; rfl) le
  obtain ⟨_,row',slot⟩ := Option.bind_eq_some_iff.mp own
  cases row.symm.trans row'
  obtain ⟨_,hc',at',valid⟩ := T.valid le row
  cases hc.symm.trans hc'
  rcases ((Project.Cluster.round_record (m := 2) (c := k) valid).1 slot (List.mem_singleton_self _)).2 with ⟨o,_,eq,rfl,rfl,clu,peer,g,line⟩ | ⟨_,_,_,bad⟩
  swap; · cases bad
  refine ⟨t,m,o,x,na,le,⟨c,hc,?_⟩,peer,by cases eq; exact ev⟩
  have line := List.all_eq_true.mp arrive_lines ((g,.cluArrive o),((v.run t).st m).pc) (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  simp only [Bool.not_true,Bool.false_or,at'.1] at line
  have line : c.spot.pc = 97 ∨ c.spot.pc = 115 ∨ c.spot.pc = 125 := by simpa using line
  have is (x : Nat → Nat) : isHalf (callAt t c.spot x) = true := by unfold callAt; rcases line with e | e | e <;> rw [e] <;> rfl
  have yes : half c := half_of (call_line T.reckoned T.host (List.mem_of_getElem? hc) op ((v.run t).st m)) (is _)
  exact (Option.some.inj (half_at.mpr ⟨m,c,hc,yes,(T.clu le hc).symm.trans clu,rfl⟩)).symm

/-- The wait of the last round, in a thread's record of it. -/
theorem Did.round {T : Tale v live wins} (a : Did T t (heading 156) m r) (le : m ≤ live t) : ∃ z, r.own[2]? = some [.acc ⟨[((ℓ.prog program).env t).round 2],
    .read (.strong .acquire .cluster) (.wait (.reached ((ℓ.prog program).env t).cluSize)) z⟩] := by
  have run := a.took
  change Took _ _ .cluWait _ _ at run
  obtain ⟨_,_,z,rfl,_⟩ := Shape.cluWait a.clean run
  obtain ⟨c,hc,_,at_⟩ := a.slot
  exact ⟨z,by rw [T.clu le hc,(half_here (i := 5) rfl hc at_).2]; rfl⟩

/-- **A returned wait of the last round saw every thread of its pair arrive.** -/
theorem round_seen (T : Tale v live wins) {j : Nat} {z : Val} (same : pair s = pair t)
    (eb : G.ev q = .own t (t,j) 2 (.acc ⟨[((ℓ.prog program).env t).round 2],
      .read (.strong .acquire .cluster) (.wait (.reached ((ℓ.prog program).env t).cluSize)) z⟩)) :
    ∃ a o x i, i ≤ live s ∧ (∃ c : Slot, (tape s (wins s))[i]? = some c ∧ c.spot = heading 125) ∧
      G.ev a = .own s (s,i) 2 (.acc ⟨[((ℓ.prog program).env t).round 2],.rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none x⟩) ∧ G.Obs a q := by
  let P := ℓ.prog program
  let peers := Finset.univ.filter fun y => P.clu (P.cta y) = P.clu (P.cta t)
  have hx := v.index.part.events
  have thread {e y} {i k : Nat} {z : Ev Loc} (ev : G.ev e = .own y (y,i) k z) : G.thOf e = some y := by simp [thOf,ev]
  have size : (P.env t).cluSize = peers.card := (ℓ.prog_launch program T.host.admits t).2.1
  have count : G.Counted ((P.env t).round 2) := Project.Cluster.counted v.issued hx _ _
  obtain ⟨a,arr,th,_,obs⟩ := count.reunion v.admitted (Counted.finite hx _) peers size.ge
    (fun a ha => by obtain ⟨y,_,_,_,_,_,_,clu,ev⟩ := last_arrival T ha; exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,clu⟩,thread ev⟩)
    (by
      intro e he f hf eq
      obtain ⟨y,_,_,_,ny,_,⟨c,hc,sc⟩,_,ev⟩ := last_arrival T he
      obtain ⟨y',_,_,_,ny',_,⟨c',hc',sc'⟩,_,ev'⟩ := last_arrival T hf
      obtain rfl := Option.some.inj ((thread ev).symm.trans (eq.trans (thread ev')))
      obtain rfl := (T.order hc hc').2.mp (sc.trans sc'.symm)
      exact v.index.inj (ny.trans ny'.symm)) eb s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.host.clu_same same⟩)
  obtain ⟨_,i,o,x,_,le,at_,_,ea⟩ := last_arrival T arr
  obtain rfl := Option.some.inj ((thread ea).symm.trans th)
  refine ⟨a,o,x,i,le,at_,ea,obs (MorallyStrong.of_acc ea eb (.inr ⟨?_,?_⟩))⟩
  all_goals simp [ScopeIncludes,scope?,acc?,ea,eb,Op.scope?,own_clu v T.host ea eb same]

/-! ## The initialization of a word -/

/-- The line that initializes a word. -/
def Word.line : Word → Nat
  | .full _ s => 75 + s | .empty _ s => 85 + s | .accFull _ => 104 | .accEmpty _ => 111 | .paired _ => 122

theorem Word.seed (real : w.Real ℓ) : (w.line,w.off,w.size) ∈ seeds0 ++ seeds5 := by
  cases w with
  | full z s => exact (by decide : ∀ s < 5, (75+s,8*s,1) ∈ seeds0 ++ seeds5) s real.2
  | empty z s => exact (by decide : ∀ s < 5, (85+s,40+8*s,1) ∈ seeds0 ++ seeds5) s real.2
  | accFull => exact (by decide : (104,80,1) ∈ seeds0 ++ seeds5)
  | accEmpty => exact (by decide : (111,88,256) ∈ seeds0 ++ seeds5)
  | paired => exact (by decide : (122,96,32) ∈ seeds0 ++ seeds5)

theorem seeds_apart : ∀ x ∈ seeds0 ++ seeds5, ∀ y ∈ seeds0 ++ seeds5, x.2.1 < y.2.1 + 8 → y.2.1 < x.2.1 + 8 → x = y := by decide

/-- Who initializes: the elected lane of warp 0 or of the loader. -/
theorem seed_made {win : Bool} {o n : Nat} (seed : (p.pc,o,n) ∈ seeds0 ++ seeds5) : Made t win p ↔ p = heading p.pc ∧ win ∧
    t.2.val / 32 = if (p.pc,o,n) ∈ seeds0 then 0 else 5 := by
  obtain ⟨line,head,a,b,c,d⟩ := Role.Ok.each (P := fun r => ∀ x ∈ seeds0 ++ seeds5, x.1 ∈ control ∧ r.inHead x.1 = (r.win && r.w == if x ∈ seeds0 then 0 else 5) ∧
    r.inOpening x.1 = false ∧ (∀ b, r.inStep b x.1 = false) ∧ r.inClosing x.1 = false ∧ r.inTail x.1 = false) (by decide +kernel) (Host.kind_role t win) _ seed
  dsimp only at line head a b c d
  have k0 : kind t = 0 ↔ t.2.val / 32 = 0 := by unfold kind; split_ifs <;> simp_all <;> omega
  have k5 : kind t = 5 ↔ t.2.val / 32 = 5 := by unfold kind; split_ifs <;> simp_all <;> omega
  rw [made_iff line]
  simp only [head,a,b,c,d]
  by_cases h : (p.pc,o,n) ∈ seeds0 <;> simp [h,role,k0,k5]

/-- Event `z` initializes the mbarrier of CTA `u` that line `q` does. -/
def Began (v : View ℓ runs G) (live : Thread ℓ → Nat) (wins : Thread ℓ → Bool) (u q : Nat) (z : E) : Prop :=
  ∃ t, t.1.val = u ∧ Happens v live wins t (heading q) (.own 0 0) z

/-- Event `z` initializes word `w`. -/
abbrev Seeded (v : View ℓ runs G) (live : Thread ℓ → Nat) (wins : Thread ℓ → Bool) (w : Word) (z : E) : Prop := Began v live wins w.home w.line z

variable {z z' : E} {q o n : Nat}

theorem At.began {T : Tale v live wins} (a : At T z t m c r) (seed : (c.spot.pc,o,n) ∈ seeds0 ++ seeds5) (name : v.name z = .own t m 0 0) :
    Began v live wins t.1.val c.spot.pc z := ⟨t,rfl,m,c,a.le,a.slot,a.op,((seed_made seed).mp a.made).1,name⟩

/-- An mbarrier of a CTA is initialized once. -/
theorem Began.one (T : Tale v live wins) {u : Nat} (seed : (q,o,n) ∈ seeds0 ++ seeds5) (a : Began v live wins u q z) (b : Began v live wins u q z') : z = z' := by
  obtain ⟨t,home,m,c,_,hc,op,at_,name⟩ := a
  obtain ⟨t',home',m',c',_,hc',op',at_',name'⟩ := b
  have x := (seed_made (p := heading q) (t := t) (win := wins t) seed).mp ⟨c,List.mem_of_getElem? hc,op,at_⟩
  have y := (seed_made (p := heading q) (t := t') (win := wins t') seed).mp ⟨c',List.mem_of_getElem? hc',op',at_'⟩
  obtain rfl := T.picks.one t t' (home.trans home'.symm) (x.2.2.trans y.2.2.symm) x.2.1 y.2.1
  obtain rfl := (T.order hc hc').2.mp (at_.trans at_'.symm)
  exact v.index.inj (name.trans name'.symm)

/-- Event `z` initializes the mbarrier of CTA `u` that holds byte `b`, and does so once. -/
def Begins (v : View ℓ runs G) (live : Thread ℓ → Nat) (wins : Thread ℓ → Bool) (u b : Nat) (z : E) : Prop :=
  ∃ q o n, (q,o,n) ∈ seeds0 ++ seeds5 ∧ Began v live wins u q z ∧ o ≤ b ∧ b < o + 8

theorem Begins.one (T : Tale v live wins) {u b : Nat} : Begins v live wins u b z → Begins v live wins u b z' → z = z' := by
  rintro ⟨_,_,_,seed,x,_,_⟩ ⟨_,_,_,seed',y,_,_⟩
  cases seeds_apart _ seed _ seed' (by dsimp only; omega) (by dsimp only; omega)
  exact x.one T seed y

theorem Word.init_call (real : w.Real ℓ) (x : Nat → Nat) : callAt t (heading w.line) x = .mbInit (.imm (place (rank t) w.off)) (.imm w.size) := by
  cases w with
  | full z s => have := real.2; interval_cases s <;> rfl
  | empty z s => have := real.2; interval_cases s <;> rfl
  | _ => rfl

theorem Seeded.ev (T : Tale v live wins) (real : w.Real ℓ) (a : Seeded v live wins w z) : ∃ t m, t.1.val = w.home ∧ (v.name z).record = some (t,m) ∧
    G.ev z = .own t (t,m) 0 (.acc ⟨w.fp,.fresh ⟨w.size,w.size_ok⟩⟩) := by
  obtain ⟨t,home,hap⟩ := a
  obtain ⟨m,c,r,A,at_,name⟩ := hap.at_ T
  have run := A.took
  have seed := Word.seed real
  rw [show w.line = c.spot.pc by rw [at_]; rfl] at seed
  rw [at_,Word.init_call real] at run
  obtain ⟨k,hk,rfl⟩ := T.host.seeds_record seed run
  obtain rfl : k = ⟨w.size,w.size_ok⟩ := Subtype.ext hk
  exact ⟨t,m,home,A.pos,by rw [Word.fp,← home]; exact v.index.own name A.row rfl⟩

/-- A word has its initializer. -/
theorem seeder (h : Host ℓ) (pk : Picks wins) (real : w.Real ℓ) : ∃ t : Thread ℓ, t.1.val = w.home ∧ Made t (wins t) (heading w.line) := by
  have u : w.home < ℓ.nctas := by
    rw [h.ctas]
    cases w <;> simp only [Word.Real,Word.home] at real ⊢ <;> omega
  have n := h.threads
  let k := if (w.line,w.off,w.size) ∈ seeds0 then 0 else 5
  have hk : k < 6 := by dsimp only [k]; split <;> decide
  obtain ⟨t,cta,warp,win⟩ := pk.some' (⟨w.home,u⟩,⟨32*k,by omega⟩)
  refine ⟨t,cta,(seed_made (p := heading w.line) (Word.seed real)).mpr ⟨rfl,win,warp.trans ?_⟩⟩
  exact Nat.mul_div_cancel_left _ (by decide)

end Lachesis.Fp4
