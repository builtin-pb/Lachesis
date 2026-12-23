import Proofs.Snapshot.Fp8Gemm.Defined.Epilogue
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaPlays
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaRecital
import Proofs.Snapshot.Fp8Gemm.Iterations.Coverage
import Proofs.Snapshot.Fp8Gemm.Fitness

/-! # No meeting of an MMA warp fails

The warp allocates, votes for each multiply and commit of its visits when it leads its pair, gives up its permit and
frees. A follower's visits meet nobody. -/
namespace Lachesis.Gemm.Defined.Mma
open Front Project Flow Reader Iterations Relay Trace Prologue Iterations.Mma

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

theorem ending : Score.scan 1025 1081 [1026,1080] program.body := by by_reduction
theorem along : intact 1025 1081 [] program.body := by by_reduction
theorem quits : program.body[1026]? = some (none,.relinquish) := by by_reduction
theorem frees : program.body[1080]? = some (none,.dealloc (.reg 683) (.reg 904)) := by by_reduction
theorem size : program.body[1079]? = some (none,.alu .mov 904 [.imm 512]) := by by_reduction
theorem kept : Interval.check ⟨1080,1080,[904]⟩ program.body := by by_reduction
theorem beyond : Interval.check ⟨0,1080,[]⟩ program.body := by by_reduction
theorem header : Interval.check ⟨0,852,[]⟩ program.body := by by_reduction
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
variable {h : Host ℓ program a b c} (v : View h runs G) {t : Thread ℓ} {i k n : Nat}
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "A" => v.head t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

def turn (ℓ : KLaunch) (r : Nat) : List Nat := if r%2 = 0 then ballotsAt ℓ else []
def word (ℓ : KLaunch) (r n : Nat) : List Nat := (Iterations.Mma.opening ++ blocks (turn ℓ r) n) ++ [1026,1080]

theorem whole (all : Total (ℓ.prog program) runs v.name) (role : View.assigned t .mma) (hi : i ≤ (v.book t).last)
    (entry : v.entry t ≤ L) : (X).Score (A i) (A (i+1)) (turn ℓ R) := by
  obtain ⟨q,eq,back,le,prior⟩ := v.boundary t role hi entry
  unfold turn
  split
  · rename_i lead
    obtain ⟨z,_,path,_,_,score⟩ := visits v (current v role (covered v all t) lead hi)
    rw [eq]
    have both := score.complete path le back prior final (v := []) (by rfl) continueAt
    rwa [List.append_nil] at both
  rename_i odd
  refine Score.skip (v.grows t (Nat.lt_succ_self _)).le fun k lo up live => ?_
  by_contra hit
  simp only [Bool.not_eq_false] at hit
  have low := ((v.lower t i).trans lo).trans live.le
  have up' : k ≤ q := by omega
  have band : 853 ≤ ((X).st k).pc ∧ ((X).st k).pc ≤ 1024 := by
    refine ⟨?_,?_⟩
    · have := (X).past_head header (Nat.lt_of_lt_of_eq (by decide : 852 < 853) (v.header t role hi (lo.trans live.le)).1.symm) lo live.le
      omega
    rcases up'.eq_or_lt with rfl|lt
    · exact (back live.le).le
    exact (prior k lo lt live.le).le
  have mem : ((X).st k).pc ∈ meetings := by
    obtain ⟨⟨g,o⟩,line,mask⟩ := (Option.any_eq_true _ _).mp hit
    have := List.all_eq_true.mp listed ((g,o),_) (List.mk_mem_zipIdx_iff_getElem?.2 line)
    simpa [Option.isNone_eq_false_iff.mpr mask,show ¬((X).st k).pc < 372 by omega] using this
  simp only [meetings,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact odd (pair_leader v live.le (by omega) (by omega))

theorem onward (role : View.assigned t .mma) : unmaskedFor program.body (part t).delay 372 := by
  unfold View.assigned at role
  rw [part,role]
  exact selection

theorem through {p m : Nat} (all : Total (ℓ.prog program) runs v.name) (role : View.assigned t .mma)
    (f : Frontier (X) p 372 m 2) (live : p < L) (entry : v.entry t ≤ L) (hi : i ≤ (v.book t).last+1) :
    (X).Score p (A i) (Iterations.Mma.opening ++ blocks (turn ℓ R) i) := by
  obtain ⟨_,s,_⟩ := v.turns t role entry
  have second := Score.of_passage s.setup (fun _ => s.entry) startUp
  exact ((dispatched v f live (onward role)).join second).join (Score.repeatVisits fun m hm => whole v all role (by omega) entry)

/-- A lane follows the common word as far as it goes, up to the free. -/
theorem perform {p m : Nat} (all : Total (ℓ.prog program) runs v.name) (role : View.assigned t .mma)
    (aligned : AlignedTurns v t n) (f : Frontier (X) p 372 m 2) :
    ∃ b, (∀ k ≤ L, v.entry t ≤ k → ((X).st k).pc ≤ 1080 → k ≤ b) ∧ (X).Score p b (word ℓ R (n+1)) := by
  rcases le_or_gt L p with stopped|live
  · refine ⟨L+p+1,by intros; omega,by omega,by intros; omega,by intros; omega⟩
  rcases le_or_gt (v.entry t) L with entry|late
  · have up : (v.book t).last ≤ n → A ((v.book t).last+1) ≤ A (n+1) := fun h => (v.grows t).monotone (by omega)
    rcases le_or_gt (A (n+1)) L with done|short
    · have low : n ≤ (v.book t).last := by
        by_contra! lt
        have : L < A ((v.book t).last+1) := aligned.short lt (Nat.lt_succ_self _)
        have := up lt.le
        omega
      obtain rfl : (v.book t).last = n := ((aligned n low done).mpr rfl).symm
      obtain ⟨_,s,_⟩ := v.turns t role entry
      have arrive (le : A ((v.book t).last+1) ≤ L) : ((X).st (A ((v.book t).last+1))).pc = 1025 := s.visits.exit le
      obtain ⟨j,path,_⟩ := (X).cross (i := A ((v.book t).last+1)) along (fun le => by rw [arrive le]; decide)
      refine ⟨j,fun k le _ low => ?_,(through v all role f live entry le_rfl).join (Score.of_passage path arrive ending)⟩
      by_contra! after
      have := (X).past_head beyond (Nat.lt_of_lt_of_eq (by decide : 1080 < 1081) (path.endAt (by omega)).symm) after.le le
      omega
    refine ⟨A (n+1),by intros; omega,?_⟩
    rcases le_or_gt n (v.book t).last with full|few
    · exact (through v all role f live entry (by omega)).join (Score.absent le_rfl short _)
    have far := aligned.short few (Nat.lt_succ_self _)
    have part := through v all role f live entry (i := (v.book t).last+1) le_rfl
    rw [show word ℓ R (n+1) = (Iterations.Mma.opening ++ blocks (turn ℓ R) ((v.book t).last+1)) ++
        (blocks (turn ℓ R) (n+1-((v.book t).last+1)) ++ [1026,1080]) by
      rw [word,Output.blocks_split (show (v.book t).last+1 ≤ n+1 by omega)]; simp only [List.append_assoc]]
    exact part.truncate far short (part.le.trans (up few.le)) _
  exact ⟨max L (v.entry t),by intros; omega,(dispatched v f live (onward role)).join
    (Score.absent (le_max_right ..) late _)⟩

/-- What each lane offers. -/
def offer (r : Nat) : Nat → Option Nat
  | 1026 => some 0
  | 1080 => some (Nat.pair 512 0)
  | p => arguments r p

theorem relinquishes (clean : ((X).st k).fault = false) (pc : ((X).st k).pc = 1026) :
    Expected Eₜ ((X).st k) (some 0) := by
  have line : (Eₜ).code[((X).st k).pc]? = some (none,.relinquish) := by rw [pc]; exact quits
  refine ⟨_,line,rfl,Can.valid line rfl clean ⟨((fun _ => none,.num 0,.num 0),.num 0,.num 0,false),?_⟩,rfl,rfl⟩
  have al : (Eₜ).alloc = some (.alloc t.1) := rfl
  simp [Instr.step,al,Env.peerWait,tcStep,meetStep,Instr.mask,TState.val,guard,full,Option.pure_def]
  split <;> exact ⟨_,_,rfl⟩

theorem releases (zero : Handle v) (live : k ≤ L) (clean : ((X).st k).fault = false) (pc : ((X).st k).pc = 1080) :
    Expected Eₜ ((X).st k) (some (Nat.pair 512 0)) := by
  have line : (Eₜ).code[((X).st k).pc]? = some (none,.dealloc (.reg 683) (.reg 904)) := by rw [pc]; exact frees
  have addr : ((X).st k).val Eₜ (.reg 683) = some 0 := (zero t k live).1 (by omega) (by omega)
  have cols : ((X).st k).val Eₜ (.reg 904) = some 512 :=
    (X).calculate (xs := [512]) (v.start t) rfl live kept size (by omega) pc.le (fun _ _ _ => rfl)
  have al : (Eₜ).alloc = some (.alloc t.1) := rfl
  have span : (Eₜ).span 0 128 512 = some (rectangle t.1 0 128 512) := locate_span ℓ program t.1 t.2 le_rfl (by decide)
  refine ⟨_,line,rfl,Can.valid line rfl clean ⟨((fun _ => none,.num 0,.num 0),.num 0,.num 0,.num 0,false),?_⟩,?_⟩
  · simp only [Instr.step,addr,cols,show nUnits 512 = some 16 from rfl,al,Env.peerWait,Option.bind_eq_bind,Option.bind_some,
      Bool.false_eq_true,ite_false,tcStep,show unitCols*16 = 512 from rfl,span]
    simp [meetStep,Instr.mask,TState.val,guard,full,Option.pure_def]
    split <;> exact ⟨_,_,rfl⟩
  rw [ite_eq_left (by rfl)]
  exact ⟨by simp [Warp.argOf,addr,cols],rfl⟩

theorem lines (r n s : Nat) (mem : s ∈ word ℓ r n) :
    s ∈ Iterations.Mma.meetings ℓ n ∧ offer r s = arguments r s ∨ s = 1026 ∨ s = 1080 := by
  unfold word turn at mem
  rcases List.mem_append.mp mem with e|e
  · left
    have big : s ∈ Iterations.Mma.meetings ℓ n := by
      split at e
      · exact e
      rcases List.mem_append.mp e with e|e
      · exact List.mem_append_left _ e
      obtain ⟨z,zs,yes⟩ := List.mem_flatten.mp e
      rw [(List.mem_replicate.mp zs).2] at yes
      cases yes
    refine ⟨big,?_⟩
    have skip {s : Nat} (no : s ≠ 1026 ∧ s ≠ 1080) : offer r s = arguments r s := by
      unfold offer; split <;> first | rfl | exact absurd rfl no.1 | exact absurd rfl no.2
    rcases member big with o|rfl|b
    · exact skip ((by decide : ∀ s ∈ Iterations.Mma.opening, s ≠ 1026 ∧ s ≠ 1080) s o)
    · rfl
    exact skip ((by decide : ∀ s ∈ ballots.map Ballot.pc, s ≠ 1026 ∧ s ≠ 1080) s b)
  exact .inr (by simpa using e)

variable {win : Nat → Nat → Fin 32}

theorem timed {p : Nat} (N : Nat) (zero : Handle v) (elec : Warp.Elections ℓ program runs (won win)) :
    (X).Timed p (word ℓ R N) (expects (word ℓ R N) fun _ => offer R) := by
  refine Timed.of_expected fun k n _ lt clean _ _ site => ?_
  rcases lines _ _ _ (List.mem_of_getElem? site) with ⟨mem,eq⟩|pc|pc
  · rw [eq]
    exact expected v (Exist.Cluster.frame (ℓ := ℓ) decoded h.admits.tiles h.admits.even h.elements) elec lt clean mem
  · rw [pc]; exact relinquishes v clean pc
  rw [pc]; exact releases v zero lt.le clean pc

/-- No meeting of an MMA warp fails. -/
theorem clean (zero : Handle v) (all : Total (ℓ.prog program) runs v.name) (sch : (ℓ.prog program).Scheduled runs)
    (role : View.assigned t .mma) (live : k ≤ L) (entered : v.entry t ≤ k) (past : 372 < ((X).st k).pc)
    (hi : ((X).st k).pc ≤ 1081) : ((X).st k).fault = false := by
  by_contra bad
  have mem := failing v live (by omega) (by simpa using bad)
  obtain ⟨win,elections⟩ := Warp.issued_winners v.issued v.met
  obtain ⟨_,_,m,z⟩ := Prologue.round v (win := win) elections t
  obtain ⟨stream,D⟩ := CLC.responses v t.1 sch
  refine bad (Trace.agreeThrough («X» := v.run) (word := word ℓ R (stream.extra+1))
    («A» := expects (word ℓ R (stream.extra+1)) fun _ => offer R) (n := k) (p := 372) (m := m+2) (c := 2) v.met ?_ live past le_rfl).1
  intro y cta warp
  have r := role.mate cta warp
  obtain ⟨p,f⟩ := z.allLeave y cta warp
  obtain ⟨b,le,score⟩ := perform v all r (common v sch all D (by rw [InCluster,cta]) r) f
  have play := timed v (t := y) (p := p) (stream.extra+1) zero elections
  rw [cta] at score play
  refine ⟨p,b,f,fun eq => ?_,score,play⟩
  subst y
  refine le k live entered ?_
  simp only [meetings,List.mem_cons,List.not_mem_nil,or_false] at mem
  omega

end Lachesis.Gemm.Defined.Mma
