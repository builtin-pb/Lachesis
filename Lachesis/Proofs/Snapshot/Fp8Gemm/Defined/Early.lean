import Proofs.Snapshot.Fp8Gemm.Defined.Clean

/-! # Up to the load of the allocation's address, no meeting fails

The meetings that publish the address come before any use of it, so nothing here assumes its value. -/
namespace Lachesis.Gemm.Defined
open Front Project Flow Reader Iterations Trace

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem firstVisit : Interval.check ⟨0,1087,[]⟩ program.body := by by_reduction
theorem beforeLoad : Interval.check ⟨0,818,[]⟩ program.body := by by_reduction
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} (v : View h runs G) {t : Thread ℓ} {k : Nat}
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- The meetings of a role before its first visit. -/
def setup : Client → List Nat
  | .mma => Mma.opening
  | _ => [1086]

/-- What each lane offers there. -/
def offered (r : Nat) : Nat → Option Nat
  | 813 => some (Nat.pair 512 (base r 384))
  | 817 | 1086 => some 6
  | _ => none

theorem setup.score {p m : Nat} {d : Client} (work : d = .mma ∨ d = .output) (role : View.assigned t d)
    (f : Frontier (X) p 372 m 2) :
    ∃ b, (v.entry t ≤ k → k ≤ L → ((X).st k).pc < (Reader.sites d).header → k ≤ b) ∧ (X).Score p b (setup d) := by
  have onward : unmaskedFor program.body (part t).delay 372 := by
    rcases work with rfl|rfl
    · exact Mma.onward role
    exact Output.onward role
  rcases le_or_gt L p with stopped|live
  · exact ⟨L+p+1,by intros; omega,by omega,by intros; omega,by intros; omega⟩
  rcases le_or_gt (v.entry t) L with entry|late
  · obtain ⟨_,s,_⟩ := v.turns t role entry
    refine ⟨v.head t 0,fun e le low => ?_,?_⟩
    · by_contra! far
      have at_ := (v.header t role (Nat.zero_le _) (far.le.trans le)).1
      have := (X).past_head (p := (Reader.sites d).header-1) (by rcases work with rfl|rfl; exact Mma.header; exact Output.header)
        (by rw [at_]; rcases work with rfl|rfl <;> decide) far.le le
      omega
    refine (dispatched v f live onward).join (Score.of_passage s.setup (fun _ => s.entry) ?_)
    rcases work with rfl|rfl
    · exact Mma.startUp
    exact Output.started
  exact ⟨max L (v.entry t),by intros; omega,(dispatched v f live onward).join (Score.absent (le_max_right ..) late _)⟩

theorem setup.timed {p : Nat} (d : Client) (work : d = .mma ∨ d = .output) :
    (X).Timed p (setup d) (expects (setup d) fun _ => offered R) := by
  refine Timed.of_expected fun k n _ lt clean _ _ site => ?_
  have mem := List.mem_of_getElem? site
  have geo := Exist.Cluster.frame (ℓ := ℓ) decoded h.admits.tiles h.admits.even h.elements
  have six (b) (hb : b ∈ Crews.table) (pc : ((X).st k).pc = b.1) (is : Crews.number b.1 = 6) (o : offered R b.1 = some 6) :
      Expected Eₜ ((X).st k) (offered R ((X).st k).pc) := by
    have := Output.barrier v lt.le clean hb pc
    rwa [pc,is,← o,← pc] at this
  rcases work with rfl|rfl
  · simp only [setup,Mma.opening,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with pc|pc|pc
    · rw [pc]; exact Mma.allocation v geo lt.le clean pc
    · have line : (Eₜ).code[((X).st k).pc]? = some (none,.barWarp (.imm full)) := by rw [pc]; exact Mma.syncWarp
      refine ⟨_,line,rfl,Can.valid line rfl clean ⟨(fun _ => none,.num 0,.num 0),_,_,rfl⟩,?_⟩
      rw [pc]; rfl
    exact six (817,681,682,false) (by decide) pc rfl rfl
  simp only [setup,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact six (1086,906,907,true) (by decide) mem rfl rfl

theorem setup.clean {d : Client} (work : d = .mma ∨ d = .output) (role : View.assigned t d) (live : k ≤ L)
    (entered : v.entry t ≤ k) (past : 372 < ((X).st k).pc) (low : ((X).st k).pc < (Reader.sites d).header) :
    ((X).st k).fault = false := by
  obtain ⟨win,elections⟩ := Warp.issued_winners v.issued v.met
  obtain ⟨_,_,m,z⟩ := Prologue.round v (win := win) elections t
  refine (Trace.agreeThrough («X» := v.run) (word := setup d) («A» := expects (setup d) fun _ => offered R) (n := k) (p := 372)
    (m := m+2) (c := 2) v.met ?_ live past le_rfl).1
  intro y cta warp
  obtain ⟨p,f⟩ := z.allLeave y cta warp
  obtain ⟨b,le,score⟩ := setup.score v (k := k) work (role.mate cta warp) f
  exact ⟨p,b,f,fun eq => by subst y; exact le entered live low,score,by simpa only [cta] using setup.timed v (t := y) d work⟩

end Lachesis.Gemm.Defined
