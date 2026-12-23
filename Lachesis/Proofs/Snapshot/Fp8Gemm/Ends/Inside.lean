import Proofs.Snapshot.Fp8Gemm.Ends.Pairing
import Proofs.Snapshot.Fp8Gemm.Ends.Leak

/-! # Every access for another CTA lies within that CTA's life

An access for another CTA is made after its thread passes the cluster barrier, at which every CTA of the cluster has
arrived. It ends before an exit of the CTA it reaches, by the wait that asks for it. So does each reply to a
cancellation request. -/
namespace Lachesis.Gemm.Ends
open Front Project Flow Traffic Reader Prologue Output

set_option maxRecDepth 64000

section
set_option maxHeartbeats 4000000
/-- Before the cluster barrier's wait no line has an asynchronous unit in shared memory. -/
theorem quiet : (program.body.take 372).all (fun l => avoidsShared l.2 || Output.alone l.2) = true := by by_reduction
end

section
variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G} (D : Done v)
  {u : Fin ℓ.nctas} {home j : Nat} {y e : E} {win : Nat → Nat → Fin 32}

theorem home_of (v : View h runs G) (l : Loc) : G.home l = l.home := by
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := v.index.part.events
  rw [home]; rfl

theorem origin_thread (th : G.IsThread y) : G.originCta y = G.ctaOf y := by
  obtain ⟨_,_,_,_,hy⟩ := th
  rw [Exec.originCta,hy]

include D

/-- Such an access starts within the life of a CTA that has an event at all. -/
theorem Done.within (near : Near v home y) (ended : Ended G home y) : G.InLifetime home y := by
  obtain ⟨t,i,k,f,ev,hf,kind,pc,same⟩ := near
  obtain ⟨e,exit,cta,after⟩ := ended
  obtain ⟨s,_,_,he⟩ := id exit
  obtain rfl : s.1.val = home := (v.index.part.events.own_cta he).symm.trans cta
  obtain ⟨o,th,at_,before⟩ := started D.toWhole same hf pc kind
  exact ⟨⟨o,th,at_,.inr before⟩,e,exit,cta,after⟩

omit D in
/-- An access of shared memory is its own CTA's, or is made past the cluster barrier within the cluster. -/
theorem nearby (mem : G.IsMemOp y) (ni : ¬G.IsInit y) (at_ : G.In y (octet home j)) : G.originCta y = home ∨ Near v home y := by
  obtain ⟨t,k,o,row,st⟩ := v.index.standing at_ mem ni
  obtain ⟨w,hit⟩ := id st.touch
  have same := hit.locality (d := program) h.admits.tiles t.1.isLt ((v.run t).step row)
  rcases Nat.lt_or_ge ((v.run t).st k).pc 372 with early|late
  · left
    obtain ⟨g,op,site,_,run⟩ := hit.issued ((v.run t).step row)
    have line : program.body[((v.run t).st k).pc]? = some (g,op) := site
    have ok := List.all_eq_true.mp quiet (g,op) (List.mem_of_getElem? (by rw [List.getElem?_take_of_lt early]; exact line))
    dsimp only at ok
    rw [hit.shared run,Bool.false_or] at ok
    have alone := Output.unitless ok run
    have mine : home = t.1.val := by
      cases w with
      | true => exact (init_only (writers h (u := t.1) (t := t.2) (v.run t) (v.start t) hit row) early).1
      | false =>
        cases hit with
        | own hs ha m p => exact (examines h (v.run t) (v.start t) ⟨_,hs,_,ha,m,p⟩ row).1
        | unit hu => rw [alone] at hu; cases hu
    cases st with
    | own _ hy => rw [Exec.originCta,hy,mine]; exact v.cta_own hy
    | unit _ hq => rw [alone] at hq; simp at hq
  right
  cases st with
  | own _ hy => exact ⟨t,k,_,_,_,hy,.inl rfl,late,same⟩
  | @unit q n x g z _ at' hy name _ _ =>
    obtain ⟨S,hS,_⟩ := Option.bind_eq_some_iff.mp at'
    obtain ⟨_,_,_,_,_,step⟩ := hit.issued ((v.run t).step row)
    obtain ⟨c,_,own,_⟩ := Instr.step_emits step (List.ne_nil_of_mem (List.mem_of_getElem? hS))
    have hg := v.index.own (v := .issue c) name row (by have := (List.getElem?_eq_some_iff.mp hS).1; simp [own,this])
    exact ⟨t,k,_,_,_,hg,.inr (by rw [Exec.issueOf,hy]),late,same⟩

/-- **An access for another CTA lies within its life.** -/
theorem Done.remote (F : Cells.Full v win) (teams : ∀ u, Accum.Team v u win) {l : Loc} (far : G.Remote y l) : G.InLifetime (G.home l) y := by
  obtain ⟨mem,at_,space,other⟩ := far
  have home := home_of v l
  have ni : ¬G.IsInit y := by
    rintro ⟨l',z,hy⟩
    rw [Exec.In,Exec.fp,hy,List.mem_singleton] at at_
    subst at_
    exact other (by simp [Exec.originCta,Exec.ctaOf,Exec.thOf,hy])
  have ⟨_,_,_,_,_,_,_,spaces,_⟩ := v.index.part.events
  rw [spaces] at space
  rw [home] at other ⊢
  cases l with
  | cell => exact have ⟨near,ended⟩ := (D.cell F teams mem ni at_).resolve_left other; D.within near ended
  | hand => exact have ⟨near,ended⟩ := (D.hand F mem ni at_).resolve_left other; D.within near ended
  | byte name place off =>
    match place with
    | some (c,none) =>
      by_cases one : name = "_ZN7cutlass4smemE"
      swap; · exact (Shared.absent v one at_ mem ni).elim
      subst one
      refine D.within ((nearby mem ni at_).resolve_left other) ?_
      by_cases wr : G.Writes y
      · rcases D.written teams wr ni at_ with ⟨th,own⟩|seen
        · exact (other ((origin_thread th).trans own)).elim
        exact D.seen seen
      exact D.seen ((D.read teams (mem.resolve_right wr) wr at_).resolve_left other)
    | some (c,some _) => rcases space with e|e <;> cases e
    | none =>
      exfalso
      change program.V.spaceOf (.byte name none off) = _ ∨ program.V.spaceOf (.byte name none off) = _ at space
      unfold Vars.spaceOf at space
      split at space <;> rcases space with e|e <;> cases e
  | heap => rcases space with e|e <;> cases e
  | _ => rcases space with e|e <;> cases e

/-- **Every reply to a cancellation request lands within its CTA's life.** -/
theorem Done.answers {l : Loc} (work : G.CancelIn y l) : G.InLifetime (G.home l) y := by
  obtain ⟨at_,f,raw,issued,op⟩ := work
  obtain ⟨t,rec,st,hf⟩ : ∃ t rec st, G.ev f = .own t rec st (.issue (.tryCancel raw)) := by
    unfold Exec.asyncOp at op
    split at op
    · cases op; exact ⟨_,_,_,by assumption⟩
    · cases op
  obtain ⟨u,here⟩ : ∃ u, InCluster ℓ u t := ⟨t.1,rfl⟩
  obtain ⟨i,_,rfl,rfl,rfl,_,bound,name⟩ := CLC.issuing v u here hf
  obtain ⟨x,hy⟩ : ∃ x, G.ev y = .unit f x := by
    cases hy : G.ev y <;> simp [Exec.issueOf,hy] at issued
    subst issued; exact ⟨_,rfl⟩
  obtain ⟨t',k,q,n,o,x',pos,row,hit,name',eq⟩ := Prog.unit_name v.index.atName hy
  obtain ⟨rfl,rfl,_⟩ := Name.own.inj (name'.symm.trans name)
  obtain ⟨_,_,_,_,_,rfl⟩ := CLC.reply_row v u bound row
  obtain ⟨us,hu,hx⟩ := Option.bind_eq_some_iff.mp hit
  have wr' : x'.op.writes = true := by
    have a := List.mem_of_getElem? hu
    have b := List.mem_of_getElem? hx
    simp only [sent,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl <;> simp only [copy,List.mem_cons,List.not_mem_nil,or_false] at b <;> rcases b with rfl|rfl <;> rfl
  have wr : G.Writes y := by
    have := congrArg Op.writes (Access.mk.inj eq).2
    rw [Warp.writes_mapR,Warp.writes_mapR,wr'] at this
    rw [Exec.Writes,Exec.acc?,hy]; exact this
  have real : ¬G.IsInit y := by rintro ⟨_,_,no⟩; rw [hy] at no; cases no
  have pc := CLC.issue_pc v row (g := _) (List.mem_singleton_self _) (raw := _) (List.mem_cons_self)
  have near (r : Fin 4) : Near v (ℓ.clusters.cta u r) y := ⟨_,_,_,f,_,hf,.inr issued,by rw [pc]; decide,
    (h.member u.isLt r.isLt).2.2.trans (local_to h u (manager 0)).symm⟩
  rw [home_of v l]
  obtain ⟨r,put⟩ := CLC.classify_sent v u wr bound (by rw [pos]; rfl)
  rw [← CLC.turn_index i] at put
  rcases put with put|ready
  · obtain ⟨_,_,_,_,ev⟩ := CLC.data_event v u put
    have at_' := at_
    rw [Exec.In,Exec.fp,ev] at at_'
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp at_'
    exact D.within (near r) (D.seen (D.replied put wr real at_))
  obtain ⟨_,_,_,_,_,ev⟩ := CLC.reply_event v u ready
  rw [Exec.In,Exec.fp,ev] at at_
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp at_
  exact D.within (near r) (D.seen (D.answered (CLC.signal v u ready) (x := manager 0) (by rintro no; rw [no] at row; simp at row)))

end

/-- **No access falls outside the life of the CTA it reaches.** -/
theorem inside {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {runs : Thread ℓ → List (StepOut Loc)}
    (hr : (ℓ.prog program).Runs runs) (done : (ℓ.prog program).Complete runs) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted) : ¬G.OutsideLifetime := by
  choose S run fate using id done
  obtain ⟨v,win,F,ends⟩ := full_at h hr hx ad run
  have D : Done v := ⟨⟨F.total,F.real,hr.2.2⟩,done,fun t => by rw [ends]; exact fate t⟩
  have teams (u) : Accum.Team v u win := .issued (Exist.Cluster.frame decoded h.admits.tiles h.admits.even h.elements) hr.2.2 F.total
    ⟨fun _ _ role => ⟨F.elec,role,fun t _ _ => F.present t⟩,fun _ _ role lead => F.worker role lead⟩
  rintro ⟨y,l,far|work,out⟩
  · exact out (D.remote F teams far)
  exact out (D.answers work)

end Lachesis.Gemm.Ends
