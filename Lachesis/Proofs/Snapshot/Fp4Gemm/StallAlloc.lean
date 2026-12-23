import Proofs.Snapshot.Fp4Gemm.StallSeats
import Proofs.Snapshot.Fp4Gemm.StallPassed
import Proofs.Snapshot.Fp4Gemm.HandleByte
import Proofs.Snapshot.Fp4Gemm.Leader

/-! # The allocator's three steps, by places

Warp 0 of each CTA allocates Tensor Memory once in its head (line 643), gives the permit back (872) and frees the columns (881)
once each in its tail; lane 0 performs each step. The records are written out here, and nothing else changes an allocator's
word. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t s : Thread ℓ} {σ z : State} {r : StepOut Loc} {i : Instr Nat} {u : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

theorem Host.second (h : Host ℓ) : (Eₜ).peers + 1 = 33 := by rw [Warp.peers (by rw [h.threads])]

/-! ## The records -/

/-- A wait for the pair's byte, a write of it, the store of the base, the grant's wait for room, and a warp's second arrival and its wait. -/
def glance (z : Nat) (c : Cmp) (x : Nat) : List (Ev Loc) :=
  [.acc ⟨[.hand z],.read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) (.num x)⟩]
def pass (z x : Nat) : List (Ev Loc) := [.acc ⟨[.hand z],.write (.strong .relaxed .cluster) x⟩]
def save (u b : Nat) : List (Ev Loc) := [.acc ⟨bytes u hand 4,.write .weak (unitCols*b)⟩]
def ask (u b : Nat) (w : Val) : List (Ev Loc) := [.acc ⟨[.alloc u],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) w⟩]
def again (l : Loc) (w : Val) : List (Ev Loc) := [.acc ⟨[l],.rmw .weak .rendezvousArrive none w⟩]
def both' (l : Loc) (w : Val) : List (Ev Loc) := [.acc ⟨[l],.read .weak (.wait (.reached 33)) w⟩]

/-- A grant that waited for room took the columns from the first. -/
theorem fits_first {v : Val} {b : Nat} (fit : v.fits b 16) (room : (Cond.room 16).eval v = some true) : b = 0 := by
  cases v <;> simp [Cond.eval] at room
  simp only [Val.fits,TmemState.fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fit
  have cap : b+16 ≤ 16 := fit.1.2
  omega

abbrev grantCall (t : Thread ℓ) : Instr Nat := .alloc (.imm (place (rank t) hand)) (.imm 512)

/-- The even CTA's leader takes the columns in both CTAs, hands their base over and stores it. -/
theorem Host.grant0 (h : Host ℓ) (good : z.fault = false) (lane : t.2.val % 32 = 0) (even : rank t = 0) (run : Took Eₜ σ (grantCall t) r z) :
    ∃ mt b v pv u w w' cells, ∃ more : List (List (Ev Loc)), (more = [] ∨ more = [glance (2 * pair t) .eq 0]) ∧
      (∀ l ∈ cells, Away l) ∧ v.fits b 16 ∧
      r = ⟨syncEvs Eₜ σ (Nat.pair 512 (place (rank t) hand)) false mt ++ ([ask t.1.val b v,ask (other t) b pv,[.acc ⟨cells,.rmw .weak (.alloc b 16) none u⟩],
        glance (2 * pair t) .eq 0,pass (2 * pair t) (b+1),save t.1.val b] ++ (more ++
          [again ((Eₜ).meet σ.meets) w,both' ((Eₜ).meet σ.meets) w'])),[]⟩ := by
  have at_ : (Eₜ).bytes (.sp .shared) 4 4 (place (rank t) hand) = some (bytes t.1 hand 4) := h.stretch .own (by decide) (by decide) (by decide) (by decide)
  obtain ⟨mt,b,mine,theirs,v,pv,u,w,w',blk,fit,_,hm,ht,rfl,_⟩ := Shape.allocEven good (la := .alloc t.1)
    (by rw [Valid.leads h]; exact decide_eq_true lane) (k := 16) rfl rfl Valid.paired_env (Valid.window_rank h) at_ (Valid.peer_eq h).1 (by rw [even]) run
  refine ⟨mt,b,v,pv,u,w,w',mine ++ theirs,if blk then [glance (2 * pair t) .eq 0] else [],by cases blk <;> simp,?_,fit,?_⟩
  · intro l hl
    have here {l : Loc} (hl : l ∈ mine) : Away l := have ⟨_,_,loc⟩ := mapM_mem hm _ hl; located_away loc
    rcases List.mem_append.mp hl with hl | hl
    · exact here hl
    · obtain ⟨x,hx,go⟩ := mapM_mem ht _ hl
      exact peer_away (here hx) go
  · rw [Valid.hand_eq h,h.second]
    cases blk <;> rfl

/-- The odd CTA's leader waits for the base, stores it and empties the byte. -/
theorem Host.grant1 (h : Host ℓ) (good : z.fault = false) (lane : t.2.val % 32 = 0) (odd : rank t = 1) (run : Took Eₜ σ (grantCall t) r z) :
    ∃ mt b w w', r = ⟨syncEvs Eₜ σ (Nat.pair 512 (place (rank t) hand)) false mt ++ [glance (2 * pair t) .ne (b+1),save t.1.val b,pass (2 * pair t) 0,
      again ((Eₜ).meet σ.meets) w,both' ((Eₜ).meet σ.meets) w'],[]⟩ := by
  have at_ : (Eₜ).bytes (.sp .shared) 4 4 (place (rank t) hand) = some (bytes t.1 hand 4) := h.stretch .own (by decide) (by decide) (by decide) (by decide)
  obtain ⟨mt,b,w,w',rfl,_⟩ := Shape.allocOdd good (la := .alloc t.1) (by rw [Valid.leads h]; exact decide_eq_true lane) (k := 16) rfl rfl
    Valid.paired_env (Valid.window_rank h) at_ (by rw [odd]) run
  exact ⟨mt,b,w,w',by rw [Valid.hand_eq h,h.second]; rfl⟩

/-- Another lane waits for its warp, and for the leader's second arrival. -/
theorem Host.grant2 (h : Host ℓ) (good : z.fault = false) (lane : t.2.val % 32 ≠ 0) (run : Took Eₜ σ (grantCall t) r z) :
    ∃ mt w, r = ⟨syncEvs Eₜ σ (Nat.pair 512 (place (rank t) hand)) false mt ++ [both' ((Eₜ).meet σ.meets) w],[]⟩ := by
  obtain ⟨mt,w,rfl,_⟩ := Shape.allocMate good (by rw [Valid.leads h]; exact decide_eq_false lane) run
  exact ⟨mt,w,by rw [h.second]; rfl⟩

/-- What an allocation's record writes at a stage: the columns in both allocators and their cells, the pair's byte, the base. -/
inductive Granted (t : Thread ℓ) (r : StepOut Loc) : Nat → Access Loc Empty .thread → Loc → Prop
  | take {k u b : Nat} {w : Val} (even : rank t = 0) (home : k = 2 ∧ t.1.val = u ∨ k = 3 ∧ other t = u) :
      Granted t r k ⟨[.alloc u],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) w⟩ (.alloc u)
  | cell {k : Nat} {x : Access Loc Empty .thread} {l : Loc} (away : Away l) : Granted t r k x l
  | set {b : Nat} {v : Val} (even : rank t = 0) (fit : v.fits b 16) (wait : r.own[2]? = some (ask t.1.val b v)) :
      Granted t r 6 ⟨[.hand (2 * pair t)],.write (.strong .relaxed .cluster) (b+1)⟩ (.hand (2 * pair t))
  | clear (odd : rank t = 1) : Granted t r 4 ⟨[.hand (2 * pair t)],.write (.strong .relaxed .cluster) 0⟩ (.hand (2 * pair t))
  | save {k b : Nat} {l : Loc} (stage : k = if rank t = 0 then 7 else 3) (mem : l ∈ bytes t.1 hand 4) : Granted t r k ⟨bytes t.1 hand 4,.write .weak (unitCols*b)⟩ l

/-- **The writes of an allocation**, all lane 0's. -/
theorem Host.grant (h : Host ℓ) (good : z.fault = false) (run : Took Eₜ σ (grantCall t) r z) : r.unit = [] ∧ ∀ {k j x l}, (r.own[k]?).bind (·[j]?) = some (.acc x) →
    x.op.writes = true → l ∈ x.fp → l ≠ (Eₜ).meet σ.meets → j = 0 ∧ t.2.val % 32 = 0 ∧ Granted t r k x l := by
  by_cases lane : t.2.val % 32 = 0
  swap
  · obtain ⟨mt,w,rfl⟩ := h.grant2 good lane run
    refine ⟨rfl,fun {k j x l} occ wr mem no => ?_⟩
    rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv,both'] at occ <;> subst occ <;> exact absurd (List.mem_singleton.mp mem) no
  have two := rank_lt t
  rcases (show rank t = 0 ∨ rank t = 1 by omega) with even | odd
  · obtain ⟨mt,b,v,x₂,x₃,w,w',cells,more,tail,cell,fit,rfl⟩ := h.grant0 good lane even run
    refine ⟨rfl,fun {k j x l} occ wr mem no => ?_⟩
    rcases tail with rfl | rfl <;> rcases k with _|_|_|_|_|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
      simp [syncEvs,meetEv,ask,glance,pass,save,again,both'] at occ <;> subst occ <;> first
      | (cases wr; done)
      | exact absurd (List.mem_singleton.mp mem) no
      | exact ⟨rfl,lane,.cell (cell _ mem)⟩
      | exact ⟨rfl,lane,.save (by rw [ite_eq_left even]) mem⟩
      | (obtain rfl := List.mem_singleton.mp mem; first
         | exact ⟨rfl,lane,.take even (.inl ⟨rfl,rfl⟩)⟩ | exact ⟨rfl,lane,.take even (.inr ⟨rfl,rfl⟩)⟩ | exact ⟨rfl,lane,.set even fit rfl⟩)
  · obtain ⟨mt,b,w,w',rfl⟩ := h.grant1 good lane odd run
    refine ⟨rfl,fun {k j x l} occ wr mem no => ?_⟩
    rcases k with _|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
      simp [syncEvs,meetEv,glance,pass,save,again,both'] at occ <;> subst occ <;> first
      | (cases wr; done)
      | exact absurd (List.mem_singleton.mp mem) no
      | exact ⟨rfl,lane,.save (by rw [ite_eq_right (by omega)]) mem⟩
      | (obtain rfl := List.mem_singleton.mp mem; exact ⟨rfl,lane,.clear odd⟩)

/-- A step of the leader's, and then perhaps a wait for the other CTA's. -/
def peek (u : Nat) (c : Cond) (w : Val) : List (Ev Loc) := [.acc ⟨[.alloc u],.read .weak (.wait c) w⟩]

theorem Host.quit (h : Host ℓ) (good : z.fault = false) (run : Took Eₜ σ .relinquish r z) :
    ∃ mt v w, ∃ blk : Bool, r = ⟨syncEvs Eₜ σ 0 false mt ++ ((if t.2.val % 32 = 0 then [[.acc ⟨[.alloc t.1],.rmw .weak .relinquish none v⟩]] else []) ++
      if blk then [peek (other t) .relinquished w] else []),[]⟩ := by
  obtain ⟨mt,v,w,blk,rfl,_⟩ := Shape.relinquish good (la := .alloc t.1) rfl Valid.paired_env (Valid.peer_eq h).1 run
  refine ⟨mt,v,w,blk,?_⟩
  rw [Valid.leads h]; simp only [decide_eq_true_eq]; rfl

theorem Host.free (h : Host ℓ) (good : z.fault = false) (run : Took Eₜ σ (.dealloc (.imm 0) (.imm 512)) r z) :
    ∃ mt v x w cells, ∃ blk : Bool, r = ⟨syncEvs Eₜ σ (Nat.pair 512 0) false mt ++ ((if t.2.val % 32 = 0 then
      [[.acc ⟨[.alloc t.1],.rmw .weak (.dealloc 0 16) none v⟩,.acc ⟨cells,.rmw .weak (.dealloc 0 16) none x⟩]] else []) ++
      if blk then [peek (other t) (.freed 0 16) w] else []),[]⟩ ∧ ∀ l ∈ cells, ∀ u, l ≠ .alloc u ∧ l ≠ .hand u := by
  have span : (Eₜ).span 0 128 512 = some (rectangle t.1 0 128 512) := locate_span ℓ program t.1 t.2 le_rfl (by decide)
  obtain ⟨mt,v,x,w,blk,rfl,_⟩ := Shape.dealloc good (la := .alloc t.1) rfl Valid.paired_env (Valid.peer_eq h).1 (k := 16) rfl span run
  refine ⟨mt,v,x,w,rectangle t.1 0 128 512,blk,?_,?_⟩
  · rw [Valid.leads h]; simp only [decide_eq_true_eq]; rfl
  · intro l hl
    obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp hl
    exact fun u => ⟨by simp,by simp⟩

/-! ## Reads of the byte -/

variable {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {e w : E}

/-- The byte at launch. -/
theorem hand_init (v : View ℓ runs G) {c : Nat} (init : G.IsInit e) (at_ : G.In e (.hand c)) : G.fp e = [.hand c] ∧ G.Writes e ∧ G.wv e = .num 0 := by
  obtain ⟨l,z,hw⟩ := init
  obtain rfl : l = .hand c := by simpa [Exec.In,Exec.fp,hw,eq_comm] using at_
  obtain ⟨y,hy⟩ := v.index.part.initial (.hand c)
  obtain rfl := v.index.part.events.init_unique hw hy
  exact ⟨by rw [Exec.fp,hw],by simp [Exec.Writes,hw],by rw [Exec.wv,hw]; exact (Event.init.inj (hw.symm.trans hy)).2⟩

/-- A read of the byte returns what was written there. -/
theorem hand_value (v : View ℓ runs G) {c x : Nat} (rf : G.rf w (.hand c) e) (fp : G.fp e = [.hand c]) (fpw : G.fp w = [.hand c]) (wv : G.wv w = .num x)
    (small : x < 256) : G.rv e = .num x := by
  rw [← wv]
  refine v.admitted.rv_eq (v.admitted.wf.rf_wf _ _ _ rf).2.1 (fun l hl => ?_) (fpw.trans fp.symm) (.inr ⟨x,8,wv,fun l hl => ?_,by simpa [fp] using small⟩)
  · rw [Exec.In,fp,List.mem_singleton] at hl; exact hl ▸ rf
  · rw [fp,List.mem_singleton] at hl; rw [hl,v.index.part.events.space]; rfl

end Lachesis.Fp4
