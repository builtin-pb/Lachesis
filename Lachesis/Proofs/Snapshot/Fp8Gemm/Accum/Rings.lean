import Proofs.Snapshot.Fp8Gemm.Accum.Account
import Proofs.Snapshot.Fp8Gemm.Cells.Rings

/-! # The matching as orders between events

Issued runs and stalled ones both give the ledger; from the ledger, each returned wait has observed the commit, the
give-backs or the arrivals it stands for (`Cells.Rings`). -/
namespace Lachesis.Gemm.Accum
open Front Project Flow Reader Iterations Prologue Cells
open Inputs (group lead)

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {u : Fin ℓ.nctas} {win : Nat → Nat → Fin 32}
  {x y : Actor} {t : Thread ℓ} {i j k m n : Nat} {e f q : E} {w : Word} {s : Fin 4}

/-- In an issued run no vote fails, by the lanes' agreement. -/
theorem Team.issued (geo : Exist.Cluster.Frame ℓ program) (sch : (ℓ.prog program).Scheduled runs)
    (total : Total (ℓ.prog program) runs v.name) (team : Workers v u win) : Team v u win :=
  ⟨team,fun _ here role even _ lt pc => (Mma.agreement v geo sch total (team.multiply _ here role even).elec role even
    lt.le (by rw [pc]; decide) (by rw [pc]; decide)).1⟩

/-- In a stall every retained step is valid. -/
theorem Team.stopped {C : Stall (ℓ.prog program)} {v : View h C.runs C.H} (f : Halt v u) (team : Workers v u win) :
    Team v u win := ⟨team,fun t _ _ _ _ lt _ => by rw [f.actual]; exact (C.tape t).fault_free lt⟩

/-- So does the retained part of every stall. -/
theorem stopped (h : Host ℓ program a b c) (hang : (ℓ.prog program).Hangs) :
    ∃ (C : Stall (ℓ.prog program)) (v : View h C.runs C.H) (u : Fin ℓ.nctas) (win : Nat → Nat → Fin 32),
      Nonempty (Halt v u) ∧ Team v u win ∧ (Inputs.ledger v u win).Matched C.H ∧ (ledger v u win).Matched C.H := by
  obtain ⟨C,v,u,win,⟨f⟩,team,all⟩ := Inputs.stopped h hang
  exact ⟨C,v,u,win,⟨f⟩,.stopped f team,all,matched (.stopped f team)⟩

theorem paired_iff : Paired ℓ u (place h u y).1 ↔ y.1.1.val/2 = ℓ.clusters.rank u/2 := by
  have low := h.rank_lt u
  have self : ℓ.clusters.cta u (ℓ.clusters.rank u) = u.val := Clusters.cta_rank h.admits.tiles u.isLt u.isLt rfl
  have at_ (r : Nat) (hr : r < 4) : ℓ.clusters.cta u y.1.1 = ℓ.clusters.cta u r ↔ y.1.1.val = r := by
    refine ⟨fun eq => ?_,fun eq => by rw [eq]⟩
    exact (h.member u.isLt y.1.1.isLt).2.1.symm.trans ((congrArg ℓ.clusters.rank eq).trans (h.member u.isLt hr).2.1)
  have flip : ℓ.clusters.rank u ^^^ 1 < 4 ∧ ∀ r, r/2 = ℓ.clusters.rank u/2 ↔
      r = ℓ.clusters.rank u ∨ r = ℓ.clusters.rank u ^^^ 1 := by
    generalize ℓ.clusters.rank u = q at low
    refine ⟨by interval_cases q <;> decide,fun r => ?_⟩
    interval_cases q <;> simp only [Nat.reduceXor] <;> omega
  unfold Paired Grant.mate
  rw [flip.2,← at_ _ low,← at_ _ flip.1,self,Fin.ext_iff]
  rfl

include v in
/-- A cluster-scoped arrival that a wait stands for is observed by it. -/
theorem cluster_seen {op op' : Op Empty .thread} {ls : List Loc} (car : Protocol.Carries G e q)
    (he : G.ev e = .own (place h u y) (place h u y,j) 0 (.acc ⟨ls,op⟩))
    (hq : G.ev q = .own (place h u x) (place h u x,k) 1 (.acc ⟨ls,op'⟩))
    (one : op.scope? = some .cluster) (two : op'.scope? = some .cluster) : G.Obs e q := by
  have clu := (v.cluster_own he).trans (v.cluster_own hq).symm
  refine car.observes (.of_acc he hq (.inr ⟨?_,?_⟩))
  · rw [Exec.ScopeIncludes,show G.scope? e = some .cluster by simp [Exec.scope?,Exec.acc?,he,one]]; exact clu
  rw [Exec.ScopeIncludes,show G.scope? q = some .cluster by simp [Exec.scope?,Exec.acc?,hq,two]]; exact clu.symm

variable (team : Team v u win)
include team

theorem delivered (ask : Asked v u w n q) (lt : m < n) (seat : y ∈ seats u win w) :
    ∃ e, (ledger v u win).Post w m y e ∧ Protocol.Carries G e q := by
  obtain ⟨le,all⟩ := (matched team).acquired ask
  exact all m (lt.trans_le le) y seat

/-- A wait for an empty accumulator has seen each give-back of an earlier visit to the slot. -/
theorem seen_empty {p : Fin 2} (hx : x.1 = (lead p,0)) (at_ : Before v (place h u x) i k)
    (pos : v.name q = .own (place h u x) k 1 0) {i' : Nat} (lt : i' < i) (same : i'%4 = i%4)
    (hy : group y.1.1 = p) (high : 4 ≤ y.1.2.val) :
    ∃ j e, Cells.Event v (place h u y) 1740 i' j ∧ v.name e = .own (place h u y) j 0 0 ∧ G.Obs e q := by
  have ask : Asked v u (.empty p ⟨slot i,slot_lt i⟩) (i/4) q := .empty hx (by rwa [unturn]) pos
  obtain ⟨e,pay,car⟩ := delivered team ask (m := i'/4) (y := y) (by omega)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy,high⟩)
  have fp := (pays team pay).choose_spec.2.2.2.1
  cases pay.2 with
  | @empty _ _ _ _ j _ atY _ posY =>
    rw [show (⟨slot i,slot_lt i⟩ : Fin 4) = ⟨slot i',slot_lt i'⟩ from Fin.ext same.symm,unturn] at atY
    have live := v.index.record (e := e) (t := place h u y) (i := j) (by rw [posY]; rfl)
    have row := List.getElem?_eq_getElem live
    obtain ⟨z,eq⟩ := empty_row (role_output high) atY row
    have ev := v.index.own posY row (by rw [eq]; rfl)
    obtain ⟨x',k',z',evq,_⟩ := asked_event team ask
    rw [Exec.fp,ev] at fp
    simp only [Ev.fp] at fp
    rw [fp] at ev
    exact ⟨j,e,⟨atY.toWithin,live,atY.pc⟩,posY,cluster_seen (v := v) car ev evq rfl rfl⟩

omit team in
theorem paired_place {t t' : Thread ℓ} (pair : Paired ℓ t.1 t'.1) (h : Host ℓ program a b c) :
    ∃ y, place h t.1 y = t' := by
  refine place_covers h ?_
  rcases pair with eq|eq
  · unfold InCluster; rw [eq]
  have low := h.rank_lt t.1
  have flip : ℓ.clusters.rank t.1 ^^^ 1 < 4 := by
    generalize ℓ.clusters.rank t.1 = q at low ⊢
    interval_cases q <;> decide
  unfold InCluster
  rw [eq]
  exact (h.member t.1.isLt flip).2.2

omit team in
/-- A leading MMA lane in its cluster's coordinates. -/
theorem lead_place {t : Thread ℓ} (l : Leads ℓ t.1 t) (h : Host ℓ program a b c) :
    ∃ x, place h t.1 x = t ∧ x.1 = (lead (group x.1.1),0) := by
  obtain ⟨x,eq⟩ := place_covers (u := t.1) h (t := t) rfl
  have even := l.lead
  have warp := l.warp
  rw [← eq,Gemm.place_rank] at even
  rw [← eq,place_warp] at warp
  exact ⟨x,eq,Prod.ext (Fin.ext (by simp only [lead,Inputs.group]; omega)) (Fin.ext warp)⟩

omit team in
/-- **What each wait of the accumulator ring and of the teardown has observed**, in every issued run. -/
theorem rings (sch : (ℓ.prog program).Scheduled runs) (total : Total (ℓ.prog program) runs v.name)
    (all : ∀ u, Workers v u win) : Rings v win := by
  have geo : Exist.Cluster.Frame ℓ program := Exist.Cluster.frame decoded h.admits.tiles h.admits.even h.elements
  have team (u) : Team v u win := .issued geo sch total (all u)
  constructor
  · intro t i k q high at_ pos
    obtain ⟨x,eq⟩ := place_covers (u := t.1) h (t := t) rfl
    have rank : ℓ.clusters.rank t.1 = x.1.1 := by
      have := Gemm.place_rank h t.1 x; rw [eq] at this; exact this
    have high' : 4 ≤ x.1.2.val := by rw [← place_warp h t.1 x,eq]; exact high
    have at' : v.At (place h t.1 x) 1401 (turn ⟨slot i,slot_lt i⟩ (i/4)) k := by
      rw [eq,unturn]; exact ⟨at_.visit,at_.live.le,at_.line⟩
    have ask : Asked v t.1 (.full x.1.1 ⟨slot i,slot_lt i⟩) (i/4+1) q := .full rfl high' at' (by rw [eq]; exact pos)
    obtain ⟨s,pay,car⟩ := delivered (team t.1) ask (m := i/4) (Nat.lt_succ_self _) (Finset.mem_singleton_self _)
    have fp := (pays (team t.1) pay).choose_spec.2.2.2.1
    generalize hy : committer t.1 win (group x.1.1) = y at pay
    have shape : y.1 = (lead (group x.1.1),0) := by rw [← hy]; rfl
    cases pay.2 with
    | @full _ _ _ _ j _ atY zero posY =>
      rw [unturn] at atY
      obtain ⟨work,votes⟩ := worker (team t.1) shape
      obtain ⟨_,_,g,z,_,issue,ev⟩ := full_event (w := work) votes atY posY
      obtain ⟨x',k',z',evq,home⟩ := asked_event (team t.1) ask
      rw [Exec.fp,ev] at fp
      simp only [Access.signal] at fp
      rw [fp] at ev
      have near : G.ctaOf s = G.ctaOf q :=
        (v.cta_unit (n := 7) (off := Word.offset _) issue ev).trans ((v.cta_own evq).trans home).symm
      obtain ⟨pair,obs,_⟩ := car.landed ev evq near
      have sync := LemSync.handoff_sync (by rw [Exec.Writes,Exec.acc?,ev]; rfl) (by rw [Exec.rel,Exec.acc?,ev]; rfl) evq
        (by rw [Exec.acq,Exec.acc?,evq]; rfl) obs pair
      refine ⟨place h t.1 y,j,s,g,_,z,⟨paired_iff.mpr ?_,?_,?_⟩,(full_row work votes atY).1,
        ⟨atY.toWithin,v.index.record (e := s) (by rw [posY]; rfl),atY.pc⟩,by rw [rank]; exact posY,ev,issue,obs,sync⟩
      · rw [shape,rank]; simp only [lead,Inputs.group]; omega
      · rw [Gemm.place_rank,shape]; simp only [lead]; omega
      rw [place_warp,shape]; rfl
  · intro t i i' k q l at_ pos lt same t' pair high
    obtain ⟨x,eq,hx⟩ := lead_place l h
    obtain ⟨y,rfl⟩ := paired_place pair h
    rw [← eq] at pos
    rw [place_warp] at high
    refine seen_empty (team t.1) hx (.inl ?_) pos lt same ?_ high
    · rw [eq]; exact ⟨at_.visit,at_.live.le,at_.line⟩
    have := paired_iff.mp pair
    have rank := Gemm.place_rank h t.1 x
    rw [eq] at rank
    rw [rank] at this
    exact Fin.ext this
  · intro t i' n k q l live small pc pos le same t' pair high
    obtain ⟨x,eq,hx⟩ := lead_place l h
    obtain ⟨y,rfl⟩ := paired_place pair h
    rw [← eq] at pos
    rw [place_warp] at high
    refine seen_empty (team t.1) hx (i := (v.book t).last+1+n) (.inr ⟨⟨n,small⟩,by rw [eq],?_,?_⟩) pos (by omega) same ?_ high
    · rw [eq]; exact live.le
    · rw [eq]; exact pc
    have := paired_iff.mp pair
    have rank := Gemm.place_rank h t.1 x
    rw [eq] at rank
    rw [rank] at this
    exact Fin.ext this
  intro t k q warp live pc pos t' mate' warp'
  obtain ⟨x,eq⟩ := place_covers (u := t.1) h (t := t) rfl
  obtain ⟨y,rfl⟩ := paired_place (t := t) (.inr mate') h
  have rank : ℓ.clusters.rank t.1 = x.1.1 := by
    have := Gemm.place_rank h t.1 x; rw [eq] at this; exact this
  have hx : x.1 = (x.1.1,0) := Prod.ext rfl (Fin.ext (by rw [← place_warp h t.1 x,eq]; exact warp))
  have hy : y.1 = (mate x.1.1,0) := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext (by rw [← place_warp h t.1 y]; exact warp'))
    rw [← Gemm.place_rank h t.1 y,mate',Grant.mate]
    have flip : ℓ.clusters.rank t.1 ^^^ 1 = (mate x.1.1).val := by rw [rank]; rfl
    rw [flip]
    exact (h.member t.1.isLt (mate x.1.1).isLt).2.1
  have ask : Asked v t.1 (.close x.1.1) 1 q := .close (k := k) hx (by rw [eq]; exact live.le) (by rw [eq]; exact pc) (by rw [eq]; exact pos)
  obtain ⟨e,pay,car⟩ := delivered (team t.1) ask (m := 0) (y := y) Nat.one_pos
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
  have fp := (pays (team t.1) pay).choose_spec.2.2.2.1
  cases pay.2 with
  | @close _ _ j _ le pc' posY =>
    have live' := v.index.record (e := e) (t := place h t.1 y) (i := j) (by rw [posY]; rfl)
    have line : ((v.run (place h t.1 y)).st j).pc = 1065 ∨ ((v.run (place h t.1 y)).st j).pc = 1078 := by
      rw [pc']; unfold payAt; split <;> simp
    have row := List.getElem?_eq_getElem live'
    obtain ⟨o,z,form⟩ := close_row le line row
    have ev := v.index.own posY row (by rw [form]; rfl)
    obtain ⟨x',k',z',evq,_⟩ := asked_event (team t.1) ask
    rw [Exec.fp,ev] at fp
    simp only [Ev.fp] at fp
    rw [fp] at ev
    exact ⟨j,e,live',by rw [pc',payAt,Gemm.place_rank],posY,cluster_seen (v := v) car ev evq rfl rfl⟩

end Lachesis.Gemm.Accum
