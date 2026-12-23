import Proofs.Snapshot.Fp4Gemm.ValidShape
import Proofs.Snapshot.Fp4Gemm.Leader

/-! # What a thread's own calls access

Loads and stores, fences, the calls that meet a warp or a CTA, the mbarriers' waits and initializations, and the allocator's
calls. -/
namespace Lachesis.Fp4.Valid
open Front Static Project Warp Flow

variable {ℓ : KLaunch} {t : Thread ℓ} {p : Nat} {s z : State} {r : StepOut Loc}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-! ## Data, fences and registers -/

section
variable {e : Env Nat Loc}

/-- The word that holds Tensor Memory's address. -/
theorem word_soft {u : Nat} : ∀ l ∈ bytes u hand 4, Soft l := bytes_soft (by decide)

/-- Stages whose accesses are data, all in one. -/
theorem data_kind {st : List (Ev Loc)} (h : ∀ x ∈ st, ∃ a, x = .acc a ∧ (moves a.op = true ∧ ∀ l ∈ a.fp, Soft l) ∧ (p = 643 → a.op.writes = true)) :
    Kinds t p ⟨[st],[]⟩ := by
  refine ⟨fun {_ _ _} h' => (?_ : Each (Act t p) [st]) _ _ _ h',by simp⟩
  refine each_cons.mpr ⟨fun j a e => ?_,each_nil⟩
  obtain ⟨_,e',m,w⟩ := h _ (List.mem_of_getElem? e); cases e'; exact .moved m w

theorem loads_kind {o : Strength Rd} {sp : Win} {k a : Nat} {ds : List Nat} {ls : List (List Loc)} (line : p ≠ 643) (at_ : e.elems sp k ds.length a = some ls)
    (soft : ∀ fp ∈ ls, ∀ l ∈ fp, Soft l) (run : Took e s (.ld o sp k ds (.imm a)) r z) : Kinds t p r := by
  obtain ⟨cs,_,_,rfl,_⟩ := Shape.load at_ run
  refine data_kind fun x hx => ?_
  obtain ⟨_,m,rfl⟩ := List.mem_map.mp hx
  exact ⟨_,rfl,⟨rfl,soft _ (List.of_mem_zip m).1⟩,fun e => (line e).elim⟩

theorem outer_load {o : Strength Rd} {sp : Win} {k a : Nat} {ds : List Nat} (line : p ≠ 643) (soft : ∀ {al n l}, e.locate sp al n = some l → Soft l)
    (run : Took e s (.ld o sp k ds (.imm a)) r z) : Kinds t p r := by
  cases at_ : e.elems sp k ds.length a with
  | none =>
    obtain ⟨c,step⟩ := run
    simp [Instr.step,loadStep,TState.val,at_] at step
  | some ls =>
    refine loads_kind line at_ (fun fp hf l hl => ?_) run
    simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at at_
    obtain ⟨_,_,at_⟩ := at_
    obtain ⟨_,_,at_⟩ := mapM_mem at_ _ hf
    obtain ⟨_,_,at_⟩ := mapM_mem at_ _ hl
    exact soft at_

theorem mapa_kind {d a b : Nat} (run : Took e s (.mapa d (.imm a) (.imm b)) r z) : Kinds t p r := by
  cases at_ : e.mapa a b with
  | none =>
    obtain ⟨c,step⟩ := run
    simp [Instr.step,TState.val,at_] at step
  | some x => obtain ⟨rfl,_⟩ := Shape.mapa at_ run; by_stage
end

/-- A load of Tensor Memory's address. -/
theorem word_kind (h : Host ℓ) {d : Nat} (line : p ≠ 643) (run : Took Eₜ s (.ld .weak (.sp .shared) 4 [d] (.imm (place (rank t) hand))) r z) : Kinds t p r :=
  loads_kind line (h.elems (w := 4) (m := 1) .own (by decide) (by decide) (by decide) (by decide)) (by simpa using word_soft) run

/-- A lane's four words of a stage. -/
theorem keep_kind (h : Host ℓ) {i j : Nat} (hi : i < 4) (hj : j < 4) {xs : List Nat} (four : xs.length = 4) {x : Nat → Nat}
    (run : Took Eₜ s (keep (rank t) t.2.val i j xs x) r z) : Kinds t p r := by
  have tid := t.2.isLt; have := h.threads
  have small : j ^^^ (t.2.val / 2 % 4) < 4 := Nat.xor_lt_two_pow (n := 2) hj (Nat.mod_lt _ (by decide))
  have at_ := h.elems (t := t) (w := 4) (m := xs.length) (o := stagedAt i + 64 * t.2.val + 16 * (j ^^^ (t.2.val / 2 % 4))) .own (by omega)
    (by unfold stagedAt; omega) (by rw [four]) (by rw [four]; unfold stagedAt; omega)
  obtain ⟨rfl,_⟩ := Shape.store at_ run
  refine data_kind fun x hx => ?_
  obtain ⟨_,m,rfl⟩ := List.mem_map.mp hx
  obtain ⟨n,hn,e⟩ := List.mem_map.mp (List.of_mem_zip m).1
  exact ⟨_,rfl,⟨rfl,by dsimp only; rw [← e]; exact bytes_soft (by unfold stagedAt; omega)⟩,fun _ => rfl⟩

/-! ## Meetings -/

section
variable (good : z.fault = false)
include good

theorem share_kind {d q v : Nat} (run : Took Eₜ s (share d q v) r z) : Kinds t p r := by
  obtain ⟨_,_,_,rfl,_⟩ := Shape.share good run; by_stage
theorem vote_kind {d q : Nat} (run : Took Eₜ s (vote d q) r z) : Kinds t p r := by
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := Shape.elect good run; by_stage
theorem cround_kind {o : Wr} (run : Took Eₜ s (.cluArrive o) r z) : Kinds t p r := by
  obtain ⟨_,_,_,rfl,_⟩ := Shape.cluArrive good run; by_stage; exact .count rfl (.inr ⟨_,_,rfl⟩) (.inl ⟨_,_,rfl⟩)
theorem cwait_kind (run : Took Eₜ s .cluWait r z) : Kinds t p r := by
  obtain ⟨_,_,_,rfl,_⟩ := Shape.cluWait good run; by_stage; exact .count rfl (.inr ⟨_,_,rfl⟩) (.inr ⟨_,_,_,rfl⟩)
theorem tcwait_kind (run : Took Eₜ s (.tcWait false) r z) : Kinds t p r := by
  obtain ⟨_,rfl,_⟩ := Shape.reported good run; by_stage

theorem bar_kind {b n : Nat} (which : b = 2 ∧ n = 160 ∨ b = 1 ∧ n = 128) (run : Took Eₜ s (.bar (.imm b) (.imm n) .sync) r z) : Kinds t p r := by
  obtain ⟨c,size⟩ : ∃ c, (Eₜ).barCount (n % 2^32) true = some c := by
    refine Option.isSome_iff_exists.mp ?_
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  obtain ⟨_,_,_,rfl,_⟩ := Shape.barrier good (id := ⟨b,by omega⟩) (by simp only; omega) size run
  have same : (n % 2^32,none) = form ⟨b,by omega⟩ := by rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  by_stage
  exact ⟨.bar (b := ⟨b,by omega⟩) rfl (.inl ⟨_,_,_,_,by rw [← same]⟩),.bar (b := ⟨b,by omega⟩) rfl (.inr ⟨_,_,_,rfl⟩)⟩
end

/-! ## mbarriers -/

section
variable (h : Host ℓ) {o : Nat} (hi : o + 8 ≤ 104) (al : o % 8 = 0)
include h hi al

theorem wait_kind (first : o < 40 ∨ o = 88 → rank t = 0) {q : Rd} {sc : Scope} {d b : Nat} (run : Took Eₜ s (wait q sc d (place (rank t) o) b) r z) : Kinds t p r := by
  have word : Word8 (bytes t.1 o 8) := ⟨_,o,al,hi,rfl⟩
  obtain ⟨_,_,rfl,_⟩ := Shape.wait (h.mbar .own (by omega) al) run
  by_stage; exact ⟨.query word (.inl rfl) ⟨o,rfl,⟨hi,al⟩,first⟩,.query word (.inr rfl) ⟨o,rfl,⟨hi,al⟩,first⟩⟩

theorem fresh_kind {n : Nat} (run : Took Eₜ s (.mbInit (.imm (place (rank t) o)) (.imm n)) r z) : Kinds t p r := by
  obtain ⟨_,_,rfl,_⟩ := Shape.fresh (h.mbar .own (by omega) al) run
  by_stage; exact .fresh ⟨_,o,al,hi,rfl⟩ rfl
end

/-! ## The allocator -/

section
variable (h : Host ℓ)
include h

theorem leads_zero (warp : t.2.val < 32) : (Eₜ).leads = decide (t.2.val = 0) := by rw [leads h,Nat.mod_eq_of_lt warp]

theorem alloc_kind (line : p = 643) (warp : t.2.val < 32) (good : z.fault = false)
    (ans : ∀ {k j : Nat} {a : Access Loc Empty .thread}, (r.own[k]?).bind (·[j]?) = some (.acc a) → a.op.blocks → a.op.answers)
    (run : Took Eₜ s (.alloc (.imm (place (rank t) hand)) (.imm 512)) r z) : Kinds t p r := by
  have ro := own_eq t
  have rl := rank_lt t
  have at_ : (Eₜ).bytes (.sp .shared) 4 4 (place (rank t) hand) = some (bytes t.1 hand 4) := h.stretch .own (by decide) (by decide) (by decide) (by decide)
  have peer := (peer_eq h (t := t)).1
  by_cases lead : t.2.val % 32 = 0
  swap
  · obtain ⟨_,_,rfl,_⟩ := Shape.allocMate good (by rw [leads h]; exact decide_eq_false lead) run
    by_stage
  have zero : t.2.val = 0 := by omega
  have first : (Eₜ).leads = true := by rw [leads h]; exact decide_eq_true lead
  rcases (show rank t = 0 ∨ rank t = 1 by omega) with e | e
  · obtain ⟨mt,b,mine,theirs,v,pv,u,w,w',blk,fit,_,hm,ht,rfl,_⟩ := Shape.allocEven good (la := .alloc t.1) first (k := 16) rfl rfl
      paired_env (window_rank h) at_ peer (by rw [e]) run
    have b0 : b = 0 := by
      have := ans (k := 2) (j := 0) (a := ⟨[.alloc t.1],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩) (by simp [syncEvs]) rfl
      have room : (Cond.room 16).eval v = some true := by simpa [Op.answers] using this
      cases v <;> simp [Cond.eval] at room
      simp only [Val.fits,TmemState.fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fit
      have cap : b + 16 ≤ 16 := fit.1.2
      omega
    subst b0
    have mine' : mine = rectangle t.1 0 128 512 := Option.some.inj (hm.symm.trans (locate_span ℓ program t.1 t.2 (by decide) (by decide)))
    have t0 : t.1.val = 2 * pair t := by omega
    have grants : ∀ l, l ∈ mine ++ theirs ↔ ∃ u r c, l = .cell u r c ∧ u / 2 = pair t ∧ r < 128 ∧ c < 512 := by
      have theirs' : theirs = (rectangle t.1 0 128 512).map fun l => match l with | .cell _ r c => .cell (2 * pair t + 1) r c | l => l := by
        refine Option.some.inj (ht.symm.trans ?_)
        rw [mine']
        refine mapM_some fun l hl => ?_
        obtain ⟨r,_,c,_,rfl⟩ := mem_rectangle.mp hl
        have := (peer_eq h (t := t)).2 r (0+c)
        rwa [e] at this
      intro l
      rw [mine',theirs',List.mem_append,mem_rectangle,List.mem_map]
      constructor
      · rintro (⟨r,hr,c,hc,rfl⟩ | ⟨l',m,rfl⟩)
        · exact ⟨_,r,0+c,rfl,by omega,hr,by omega⟩
        · obtain ⟨r,hr,c,hc,rfl⟩ := mem_rectangle.mp m
          exact ⟨_,r,0+c,rfl,by omega,hr,by omega⟩
      · rintro ⟨u,r,c,rfl,hu,hr,hc⟩
        rcases (show u = t.1.val ∨ u = 2 * pair t + 1 by omega) with rfl | rfl
        · exact .inl ⟨r,hr,c,hc,by rw [Nat.zero_add]⟩
        · exact .inr ⟨.cell t.1 r c,mem_rectangle.mpr ⟨r,hr,c,hc,by rw [Nat.zero_add]⟩,rfl⟩
    have he := hand_eq h (t := t)
    have busy {k j : Nat} : Act t p k j ⟨[(pairOf ℓ.clusters t.1).hand],.read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) (.num 0)⟩ := .look (by rw [he]) rfl
    have take : Act t p 2 0 ⟨[.alloc t.1],.rmw .weak (.alloc 0 16) (some (.wait (.room 16))) v⟩ := .take line zero e (.inl rfl) rfl (by simp [t0]) rfl
    have take' : Act t p 3 0 ⟨[.alloc (2 * pair t + (1 - rank t))],.rmw .weak (.alloc 0 16) (some (.wait (.room 16))) pv⟩ :=
      .take line zero e (.inr rfl) rfl (by simp [e]) rfl
    have pass : Act t p 6 0 ⟨[(pairOf ℓ.clusters t.1).hand],.write (.strong .relaxed .cluster) (0+1)⟩ := .pass line zero (by simp [e]) rfl (by rw [he]) (by simp [e])
    cases blk <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> by_stage
    · exact ⟨take,take',.grant line zero e ⟨rfl,rfl⟩ grants rfl,busy,pass,.moved ⟨rfl,word_soft⟩ fun _ => rfl⟩
    · exact ⟨take,take',.grant line zero e ⟨rfl,rfl⟩ grants rfl,busy,pass,.moved ⟨rfl,word_soft⟩ fun _ => rfl,busy⟩
  · obtain ⟨mt,b,w,w',rfl,_⟩ := Shape.allocOdd good (la := .alloc t.1) first (k := 16) rfl rfl paired_env (window_rank h) at_ (by rw [e]) run
    have he := hand_eq h (t := t)
    by_stage
    exact ⟨.look (by rw [he]) rfl,.moved ⟨rfl,word_soft⟩ fun _ => rfl,.pass line zero (by simp [e]) rfl (by rw [he]) (by simp [e])⟩

theorem quit_kind (line : p = 872) (warp : t.2.val < 32) (good : z.fault = false) (run : Took Eₜ s .relinquish r z) : Kinds t p r := by
  obtain ⟨mt,v,w,blk,rfl,_⟩ := Shape.relinquish good (la := .alloc t.1) rfl paired_env (peer_eq h).1 run
  rw [leads_zero h warp]
  have quit (zero : t.2.val = 0) : Act t p 2 0 ⟨[.alloc t.1],.rmw .weak .relinquish none v⟩ := .quit line zero ⟨rfl,rfl⟩ rfl rfl
  by_cases zero : t.2.val = 0 <;> cases blk <;> simp only [zero,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false] <;> by_stage
  exacts [quit zero,⟨quit zero,.peek rfl (.inl rfl)⟩,.peek rfl (.inl rfl)]

theorem free_kind (line : p = 881) (warp : t.2.val < 32) (good : z.fault = false) (run : Took Eₜ s (.dealloc (.imm 0) (.imm 512)) r z) : Kinds t p r := by
  obtain ⟨mt,v,u,w,blk,left,_⟩ := Shape.dealloc good (la := .alloc t.1) rfl paired_env (peer_eq h).1 (k := 16) rfl
    (locate_span ℓ program t.1 t.2 (by decide) (by decide)) run
  have cells (l : Loc) : l ∈ rectangle t.1 0 128 512 ↔ ∃ r c, l = .cell t.1 r c ∧ r < 128 ∧ c < 512 := by
    rw [mem_rectangle]
    constructor
    · rintro ⟨r,hr,c,hc,rfl⟩; exact ⟨r,0+c,rfl,hr,by omega⟩
    · rintro ⟨r,c,rfl,hr,hc⟩; exact ⟨r,hr,c,hc,by rw [Nat.zero_add]⟩
  generalize rectangle t.1 0 128 512 = cs at left cells
  subst left
  rw [leads_zero h warp]
  have drop (zero : t.2.val = 0) : Act t p 2 0 ⟨[.alloc t.1],.rmw .weak (.dealloc 0 16) none v⟩ := .drop line zero ⟨rfl,rfl⟩ rfl rfl
  have free (zero : t.2.val = 0) : Act t p 2 1 ⟨cs,.rmw .weak (.dealloc 0 16) none u⟩ := .free line zero ⟨rfl,rfl⟩ cells rfl
  by_cases zero : t.2.val = 0 <;> cases blk <;> simp only [zero,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false] <;> by_stage
  exacts [⟨drop zero,free zero⟩,⟨⟨drop zero,free zero⟩,.peek rfl (.inr rfl)⟩,.peek rfl (.inr rfl)]
end

end Lachesis.Fp4.Valid
