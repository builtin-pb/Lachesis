import Proofs.Snapshot.Fp8Gemm.Defined.Meetings
import Proofs.Snapshot.Fp8Gemm.Prologue.Path
import Proofs.Snapshot.Shared.Project.Nomination

/-! # No meeting of the common opening fails

Every warp runs the same opening up to its role: broadcasts of its number, elections, and a split cluster barrier. The
warps differ in one place, whether they enter the block their number selects. -/
namespace Lachesis.Gemm.Defined
open Front Project Flow Prologue

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} {v : View h runs G} {t : Thread ℓ} {i m n p q r w : Nat} {win : Nat → Nat → Fin 32}

/-- No visit of line `p` by the thread fails its meeting. -/
def Passes (v : View h runs G) (t : Thread ℓ) (p : Nat) : Prop :=
  ∀ i < (runs t).length, ((v.run t).st i).pc = p → ((v.run t).st (i+1)).fault = false

theorem Passes.of_frontier {i' m' c c' : Nat} (f : Frontier (v.run t) i' p m c) (next : Frontier (v.run t) (i'+1) (p+1) m' c')
    (once : Interval.check ⟨0,p,[]⟩ program.body)
    (good : i' < (runs t).length → ((v.run t).st (i'+1)).fault = false) : Passes v t p := by
  intro i lt pc
  obtain rfl := f.here once (fun l => by rw [(next.active l).1]; exact Nat.lt_succ_self p) lt pc
  exact good lt

theorem send {d : Nat} (code : Send p d) (events : (ℓ.prog program).Executes runs G)
    (f : Together v.run r w p m 0) (once : Interval.check ⟨0,p,[]⟩ program.body)
    (ht : t.1.val = r) (hw : t.2.val/32 = w) : Passes v t p := by
  obtain ⟨i,b⟩ := f t ht hw
  have small := Nat.lt_of_lt_of_eq t.2.isLt (Scheduler.threads h)
  refine .of_frontier b (code.fetch f ht hw b).1 once fun lt => ?_
  refine f.shuffled (val := w) (by rw [Scheduler.threads h]) v.issued v.met events v.admitted code.pc (by omega)
    (by omega) ?_ ht hw b lt
  intro y _ yw j lt pc
  rw [← yw]
  exact warp_value y v lt (pc.symm ▸ code.lo) (pc.symm ▸ code.hi)

theorem elect {mask dst out load : Nat} (code : Nomination program p mask dst out load)
    (elections : Warp.Elections ℓ program runs (won win)) (f : Together v.run r w p m 0)
    (once : Interval.check ⟨0,p,[]⟩ program.body) (ht : t.1.val = r) (hw : t.2.val/32 = w) : Passes v t p := by
  obtain ⟨i,b⟩ := f t ht hw
  have whole : ℓ.nthreads % 32 = 0 := by rw [Scheduler.threads h]
  have ready (y : Thread ℓ) (j) (g : Frontier (v.run y) j p m 0) (lt : j < (runs y).length) :=
    code.fullMask (v.start y) (g.active lt).1 lt.le
  refine .of_frontier b (f.elect whole v.met elections code.pick (fun y _ _ j g l => ready y j g l) ht hw b).1 once fun lt => ?_
  exact f.sound (arg := 0) v.met code.pick rfl (fun y _ _ j g l =>
    ⟨code.ready whole elections (v.start y) (g.active l).1 l.le (g.active l).2.clean,by intro bad; cases bad⟩) ht hw b lt

theorem rendezvous {ord : Option Wr} (code : program.body[p]? = some (none,Cluster.line ord)) (phase : n % 2 = Cluster.phase ord)
    (f : Together v.run r w p m n) (once : Interval.check ⟨0,p,[]⟩ program.body)
    (ht : t.1.val = r) (hw : t.2.val/32 = w) : Passes v t p := by
  obtain ⟨i,b⟩ := f t ht hw
  refine .of_frontier b (f.cluster v.met phase code ht hw b).1 once fun lt => ?_
  refine f.sound (arg := 0) v.met code (by cases ord <;> rfl) (fun y _ _ j g l => ?_) ht hw b lt
  obtain ⟨pc,clock⟩ := g.active l
  refine ⟨Can.valid (by rw [pc]; exact code) rfl clock.clean ?_,by cases ord <;> intro bad <;> cases bad⟩
  cases ord <;> refine ⟨((fun _ => none,.num 0,.num 0),.num 0),?_⟩ <;>
    simp [Cluster.line,Instr.step,meetStep,Instr.mask,TState.val,guard,clock.round,phase,Cluster.phase,full,Option.pure_def]
  all_goals split <;> exact ⟨_,_,rfl⟩

/-- A block only the selected warp enters, by a broadcast and an election. -/
theorem gated {q target d flag tmp l mask dst out load : Nat} (g : Gate p q target d flag tmp l)
    (vote : Nomination program (p+6+l) mask dst out load) (events : (ℓ.prog program).Executes runs G)
    (elections : Warp.Elections ℓ program runs (won win)) (f : Together v.run r w p m 0)
    (once : Interval.check ⟨0,p,[]⟩ program.body) (once' : Interval.check ⟨0,p+6+l,[]⟩ program.body)
    (near : gap (p+3) (p+6+l) program.body) (ht : t.1.val = r) (hw : t.2.val/32 = w) : Passes v t p ∧ Passes v t (p+6+l) := by
  refine ⟨send g.send events f once ht hw,?_⟩
  by_cases hit : w = target
  · have mid : Together v.run r w (p+3) (m+1) 0 := by
      intro y hy yw
      obtain ⟨i,b⟩ := f y hy yw
      exact ⟨i+3,by simpa only [hit,ite_true] using (g.select f hy yw b).1⟩
    exact elect vote elections (mid.skip near) once' ht hw
  intro i lt pc
  obtain ⟨_,b⟩ := f t ht hw
  have := g.vote.gt
  exact (hit ((g.select f ht hw b).2 i lt (by omega) (by omega))).elim

def votes : List (Nat × Nat × Nat × Nat × Nat) :=
  [(9,18,21,22,6),(54,57,60,61,51),(64,66,69,70,61),(110,94,97,98,107),(119,102,105,106,116),(150,122,125,126,147),
    (169,136,139,140,166),(193,153,156,157,190),(225,174,177,178,222)]

def calls : List Nat := [5,50,57,106,113,144,163,187,219,251,371]

set_option maxRecDepth 64000
set_option maxHeartbeats 30000000 in
theorem masked : (program.body.take 372).zipIdx.all (fun (l,p) =>
    l.2.mask.isNone || calls.contains p || (votes.map (·.1)).contains p) = true := by by_reduction

set_option maxHeartbeats 30000000 in
theorem voting : ∀ b ∈ votes, Nomination program b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 := by
  have test : votes.all (fun (p,mask,dst,out,load) => decide (load < p) &&
      (program.body[load]? == some (none,.alu .mov mask [.imm full]) && Interval.check ⟨load+1,p,[mask]⟩ program.body &&
      program.body[p]? == some (none,.elect dst out (.reg mask)))) = true := by by_reduction
  intro b hb
  have := List.all_eq_true.mp test b hb
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at this
  exact ⟨this.1,this.2.1.1,this.2.1.2,this.2.2⟩

set_option maxHeartbeats 30000000 in
theorem forward : (calls ++ votes.map (·.1)).all (fun p => Interval.check ⟨0,p,[]⟩ program.body) = true := by by_reduction

set_option maxHeartbeats 30000000 in
theorem near : [(57,64),(113,119),(144,150),(163,169),(187,193),(219,225)].all (fun (p,q) => gap (p+3) q program.body) = true ∧
    [6,51,107].all (fun p => gap p (p+3) program.body) = true := by exact ⟨by by_reduction,by by_reduction⟩

/-- No meeting before the roles separate fails. -/
theorem opening (v : View h runs G) (events : (ℓ.prog program).Executes runs G) (t : Thread ℓ) {i : Nat} (lt : i < (runs t).length)
    (low : ((v.run t).st i).pc < 372) : ((v.run t).st (i+1)).fault = false := by
  by_contra bad
  simp only [Bool.not_eq_false] at bad
  obtain ⟨win,elections⟩ := Warp.issued_winners v.issued v.met
  have once (p) (hp : p ∈ calls ++ votes.map (·.1)) := List.all_eq_true.mp forward p hp
  have close (p) (hp : p ∈ [(57,64),(113,119),(144,150),(163,169),(187,193),(219,225)]) := List.all_eq_true.mp near.1 p hp
  have before (p) (hp : p ∈ [6,51,107]) := List.all_eq_true.mp near.2 p hp
  have first : Together v.run t.1 (t.2.val/32) 0 0 0 := Together.first v.start
  have f5 := first.skip gap5
  have f6 := send5.pass f5
  have a := elect9.pass f6 elections
  have f50 := a.skip gap50
  have f51 := send50.pass f50
  have b := elect54.pass f51 elections
  have f57 := b.skip gap57
  obtain ⟨⟨_,d⟩,_⟩ := gate57.reach f57 elections
  have f104 := d.skip gap104
  have f105 := send104.pass f104
  have f := elect108.pass f105 elections
  have f111 := f.skip gap111
  obtain ⟨⟨_,g⟩,_⟩ := gate111.reach f111 elections
  have f142 := g.skip gap142
  obtain ⟨⟨_,i'⟩,_⟩ := gate142.reach f142 elections
  have f161 := i'.skip gap161
  obtain ⟨⟨_,j⟩,_⟩ := gate161.reach f161 elections
  have f185 := j.skip gap185
  obtain ⟨⟨_,k⟩,_⟩ := gate185.reach f185 elections
  have f217 := k.skip gap217
  obtain ⟨⟨_,l⟩,_⟩ := gate217.reach f217 elections
  have f249 : Together v.run t.1 (t.2.val/32) 251 _ 0 := fun y hy yw => by
    obtain ⟨i,b⟩ := (l.skip gap248) y hy yw
    exact ⟨i+1,(publish b).1⟩
  obtain ⟨_,_,_,z⟩ := Prologue.round v elections t
  obtain ⟨site,hit⟩ := Trace.fault_line (x := v.run t) lt bad
  have no (p) (hp : Passes v t p) (pc : ((v.run t).st i).pc = p) : False := by
    rw [hp i lt pc] at bad; contradiction
  have e63 := gated gate57 (voting (64,66,69,70,61) (by decide)) events elections f57 (once 57 (by decide)) (once 64 (by decide)) (close (57,64) (by decide)) (t := t) rfl rfl
  have e117 := gated gate111 (voting (119,102,105,106,116) (by decide)) events elections f111 (once 113 (by decide)) (once 119 (by decide)) (close (113,119) (by decide)) (t := t) rfl rfl
  have e148 := gated gate142 (voting (150,122,125,126,147) (by decide)) events elections f142 (once 144 (by decide)) (once 150 (by decide)) (close (144,150) (by decide)) (t := t) rfl rfl
  have e167 := gated gate161 (voting (169,136,139,140,166) (by decide)) events elections f161 (once 163 (by decide)) (once 169 (by decide)) (close (163,169) (by decide)) (t := t) rfl rfl
  have e191 := gated gate185 (voting (193,153,156,157,190) (by decide)) events elections f185 (once 187 (by decide)) (once 193 (by decide)) (close (187,193) (by decide)) (t := t) rfl rfl
  have e223 := gated gate217 (voting (225,174,177,178,222) (by decide)) events elections f217 (once 219 (by decide)) (once 225 (by decide)) (close (219,225) (by decide)) (t := t) rfl rfl
  obtain ⟨⟨g,o⟩,line,mask⟩ := (Option.any_eq_true _ _).mp hit
  have range := List.all_eq_true.mp masked ((g,o),((v.run t).st i).pc) (List.mk_mem_zipIdx_iff_getElem?.2 (by
    rw [List.getElem?_take_of_lt low]; exact line))
  have there : ((v.run t).st i).pc ∈ calls ++ votes.map (·.1) := by
    simpa [Option.isNone_eq_false_iff.mpr mask,-List.mem_map] using range
  have done (p) (hp : p ∈ calls ++ votes.map (·.1)) : Passes v t p := by
    have hp' := hp
    simp only [calls,votes,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
      or_false] at hp'
    rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact send send5 events f5 (once _ hp) rfl rfl
    · exact send send50 events f50 (once _ hp) rfl rfl
    · exact e63.1
    · exact send send104 events f104 (once _ hp) rfl rfl
    · exact e117.1
    · exact e148.1
    · exact e167.1
    · exact e191.1
    · exact e223.1
    · exact rendezvous (ord := some .relaxed) arrive rfl f249 (once _ hp) rfl rfl
    · exact rendezvous (ord := none) wait rfl (z.allArrive.skip gap348) (once _ hp) rfl rfl
    · exact elect (voting (9,18,21,22,6) (by decide)) elections (f6.skip (before 6 (by decide))) (once _ hp) rfl rfl
    · exact elect (voting (54,57,60,61,51) (by decide)) elections (f51.skip (before 51 (by decide))) (once _ hp) rfl rfl
    · exact e63.2
    · exact elect (voting (110,94,97,98,107) (by decide)) elections (f105.skip (before 107 (by decide))) (once _ hp) rfl rfl
    · exact e117.2
    · exact e148.2
    · exact e167.2
    · exact e191.2
    · exact e223.2
  exact no _ (done _ there) rfl

end Lachesis.Gemm.Defined
