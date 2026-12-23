import Proofs.Snapshot.Fp8Gemm.Defined.Rows
import Proofs.Snapshot.Fp8Gemm.Defined.Epilogue
import Proofs.Snapshot.Fp8Gemm.Visit
import Proofs.Snapshot.Fp8Gemm.Output.Grid
import Proofs.Snapshot.Fp8Gemm.CLC.Value

/-! # The tile a warp works on is a tile of the output

The loader and the output warps keep it alike. The row and the column come from the launch on the first visit and from the previous reply after it. A reply that says a
cluster was cancelled names that cluster's first CTA, so both stay below the grid. The third coordinate is 0 all along: the grid
has one layer. -/
namespace Lachesis.Gemm.Defined.Tile
open Front Project Flow Reader Iterations Relay Gemm.Output

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} (v : View h runs G) {t : Thread ℓ} {i j k n p q : Nat}
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "A" => v.head t
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- The role: an output warp's or the loader's. -/
@[reducible] def who : Bool → Client | true => .output | false => .loader

/-- Clusters are numbered along `N` first. -/
def swaps (ℓ : KLaunch) : Bool := alongN (M ℓ) (N ℓ)

theorem blockAt (live : k ≤ L) (lo : 0 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 1853) : ((X).st k).regs 10 = some 262144 :=
  (X).calculate (xs := [262144]) (v.start t) rfl live blockKept block lo hi (fun _ _ _ => rfl)

variable (all : Total (ℓ.prog program) runs v.name)
include all

/-- A parameter word wherever its register keeps it. -/
theorem param {off d : Nat} {ds : List Nat} (mem : (p,off,ds,q) ∈ words) (hd : ds[i]? = some d) (live : k ≤ L)
    (lo : p < ((X).st k).pc) (hi : ((X).st k).pc ≤ q) : ((X).st k).regs d = some (word ℓ (off+i*4) 4) := by
  have ok := List.all_eq_true.mp wordsAt _ mem
  simp only [fetched,Bool.and_eq_true,beq_iff_eq] at ok
  have small := (by decide : ∀ w ∈ words, w.2.1 < 262144 ∧ 0 < w.1 ∧ w.1 ≤ 1853 ∧ w.2.2.1.Nodup) _ mem
  obtain ⟨j,before,here,_,keep⟩ := Interval.source (X) ok.2 (by rw [v.start]; rfl) live lo hi
  have lt : j < L := by omega
  have line : (Eₜ).code[((X).st j).pc]? = some (none,.ld .weak (.sp .param) 4 ds (.disp 10 64 off)) := by rw [here]; exact ok.1.1
  have addr : ((X).st j).val Eₜ (.disp 10 64 off) = some (262144+off) := by
    have := blockAt v lt.le (by omega) (by omega)
    have low : off < 262144 := small.1
    simp [TState.val,this,ofInt]
    omega
  have can : Project.Ready Eₜ ((X).st j) :=
    progress_ld line ((X).unfaulted (v.start t) lt.le line rfl) addr (Warp.slotAt.footprint ok.1.2)
  have real := can.valid ((X).step (List.getElem?_eq_getElem lt))
  exact (keep d (List.mem_of_getElem? hd)).trans (v.loads (v.shown all t p) ok.1.1 ok.1.2 small.2.2.2 rfl
    (by rwa [List.getElem?_eq_getElem lt]) lt here addr hd small.1).1

theorem unswizzled (live : k ≤ L) (lo : 297 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 1852) : ((X).st k).regs 236 = some 0 := by
  rw [param v all (i := 0) (p := 297) (q := 1852) (off := 1956) (ds := [236]) (by decide) rfl live lo hi]
  have zero : word ℓ 1956 12 = 0 := h.words.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have part : word ℓ 1956 4 = word ℓ 1956 12 % 2^32 := by
    unfold word bits
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  rw [show 1956+0*4 = 1956 from rfl,part,zero]
  rfl

theorem order (live : k ≤ L) (lo : 351 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 1852) :
    ((X).st k).regs 290 = some (swaps ℓ).toNat := by
  rw [param v all (i := 0) (p := 351) (q := 1852) (off := 1968) (ds := [290]) (by decide) rfl live lo hi]
  refine congrArg some (h.words.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ?_)
  unfold swaps
  cases alongN (M ℓ) (N ℓ) <;> rfl

/-- The numbers a branch on the launch's words has seen. -/
theorem decided (live : k ≤ L) :
    (((X).st k).pc = 299 → ((X).st k).regs 237 = some 1) ∧ (((X).st k).pc = 353 → ((X).st k).regs 291 = some (if swaps ℓ then 0 else 1)) ∧
    ∀ o, (((X).st k).pc = probe o+23 → ((X).st k).regs (plainer o) = some 1) ∧
      (((X).st k).pc = probe o+74 → ((X).st k).regs (keeper o) = some (if swaps ℓ then 0 else 1)) := by
  obtain ⟨a₁,a₂,b₁,b₂,all'⟩ := tests
  have flag : (.setp .ne 32 false : AluOp).apply [(swaps ℓ).toNat,1] = if swaps ℓ then 0 else 1 := by
    cases swaps ℓ <;> rfl
  have low (o : Bool) : 543 ≤ (if o then 1130 else 543) ∧ (if o then 1130 else 543) < probe o+23 ∧ 543 ≤ probe o ∧ probe o < 1739 := by
    cases o <;> decide
  refine ⟨fun pc => ?_,fun pc => ?_,fun o => ⟨fun pc => ?_,fun pc => ?_⟩⟩
  · exact (X).calculate (xs := [0,1]) (v.start t) rfl live a₂ a₁ (by omega) (by omega) fun j lt at_ => by
      simp [TState.val,unswizzled v all (k := j) (t := t) (by omega) (by omega) (by omega)]
  · rw [← flag]
    exact (X).calculate (xs := [(swaps ℓ).toNat,1]) (v.start t) rfl live b₂ b₁ (by omega) (by omega) fun j lt at_ => by
      simp [TState.val,order v all (k := j) (t := t) (by omega) (by omega) (by omega)]
  · have := low o
    exact (X).calculate (xs := [0,1]) (v.start t) rfl live (all' o).2.1 (all' o).1 (by omega) (by omega) fun j lt at_ => by
      simp [TState.val,unswizzled v all (k := j) (t := t) (by omega) (by omega) (by omega)]
  have := low o
  rw [← flag]
  exact (X).calculate (xs := [(swaps ℓ).toNat,1]) (v.start t) rfl live (all' o).2.2.2 (all' o).2.2.1 (by omega) (by omega) fun j lt at_ => by
    simp [TState.val,order v all (k := j) (t := t) (by omega) (by omega) (by omega)]

/-- The cluster's shape as the exchange divides by it, in six registers from `r`, the last load at `p`. -/
theorem divider {p r z : Nat} (known : (p,r,z) ∈ [(356,292,368),(1208,1021,1220),(622,512,634)]) (live : k ≤ L)
    (lo : p < ((X).st k).pc) (hi : ((X).st k).pc ≤ z) :
    Has ((X).st k) [(r,some 0),(r+1,some (2^31)),(r+2,some 0),(r+3,some 2),(r+4,some (2^31)),(r+5,some 2)] := by
  obtain ⟨_,_,_,_,_,_,_,a',b',c',d',e',f',_⟩ := h.words
  have at_ {p off d q i w : Nat} {ds : List Nat} (mem : (p,off,ds,q) ∈ words) (hd : ds[i]? = some d) (eq : word ℓ (off+i*4) 4 = w)
      (l : p < ((X).st k).pc) (r : ((X).st k).pc ≤ q) : ((X).st k).regs d = some w :=
    (param v all mem hd live l r).trans (congrArg some eq)
  have mem : 2 ≤ p ∧ (p-2,1952,[r],z) ∈ words ∧ (p-1,1936,[r+1,r+2,r+3,r+4],z) ∈ words ∧ (p,1932,[r+5],z) ∈ words := by
    revert known
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false]
    rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> exact ⟨by decide,by decide,by decide,by decide⟩
  obtain ⟨two,m₁,m₂,m₃⟩ := mem
  exact ⟨at_ (i := 0) m₁ rfl f' (by omega) hi,at_ (i := 0) m₂ rfl b' (by omega) hi,at_ (i := 1) m₂ rfl c' (by omega) hi,
    at_ (i := 2) m₂ rfl d' (by omega) hi,at_ (i := 3) m₂ rfl e' (by omega) hi,at_ (i := 0) m₃ rfl a' lo hi,trivial⟩

omit all in
theorem special (h : Host ℓ program a b c) (t : Thread ℓ) :
    ((ℓ.prog program).env t).initial 2 = some (pos ℓ.grid t.1).1 ∧ ((ℓ.prog program).env t).initial 3 = some (spot ℓ t.1).1 ∧
    ((ℓ.prog program).env t).initial 4 = some (spot ℓ t.1).2 ∧ ((ℓ.prog program).env t).initial 6 = some (pos ℓ.grid t.1).2.1 ∧ ((ℓ.prog program).env t).initial 7 = some 0 := by
  have at_ := sregs
  simp only [Prod.mk.injEq] at at_
  have shape : ℓ.clusters.shape = (2,2,1) := h.cluster
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (program.sregs[2]?).map _ = _; rw [at_.1]; rfl
  · change (program.sregs[3]?).map _ = _; rw [at_.2.1]
    change some ((pos ℓ.grid t.1).1 % ℓ.clusters.shape.1) = _; rw [shape]; rfl
  · change (program.sregs[4]?).map _ = _; rw [at_.2.2.1]
    change some ((pos ℓ.grid t.1).2.1 % ℓ.clusters.shape.2.1) = _; rw [shape]; rfl
  · change (program.sregs[6]?).map _ = _; rw [at_.2.2.2.1]; rfl
  change (program.sregs[7]?).map _ = _
  rw [at_.2.2.2.2]
  change some (pos ℓ.grid t.1).2.2 = _
  have := (pos_lt (e := ℓ.grid) t.1.isLt).2.2
  rw [(grid_bounds h).1] at this
  rw [Nat.lt_one_iff.mp this]

/-- Two registers, the column then the row. -/
def pair (z : Nat × Nat) : Values := [(234,some z.2),(193,some z.1)]

/-- The three coordinates of a tile. -/
def coords (z : Nat × Nat) : Values := pair z ++ [(235,some 0)]

/-- The tile of a corner for this CTA. -/
def mine (ℓ : KLaunch) (u x y : Nat) : Nat × Nat := tile (swaps ℓ) x y (spot ℓ u).1 (spot ℓ u).2

/-- Before the roles separate the tile is the launch's. -/
theorem launched : ∃ i, (X).Passage 0 i 0 372 ∧ (X).reach i 372
    (coords (mine ℓ t.1 ((pos ℓ.grid t.1).1 - (spot ℓ t.1).1) ((pos ℓ.grid t.1).2.1 - (spot ℓ t.1).2))) := by
  have sp := special h t
  obtain ⟨px,py,-⟩ := pos_lt (e := ℓ.grid) t.1.isLt
  have bounds := grid_bounds h
  obtain ⟨i,p₁,keep⟩ := (X).cross (i := 0) early (fun _ => by rw [v.start]; exact ⟨le_rfl,Nat.zero_le _⟩)
  have r₁ : (X).reach i 252 [(2,some (pos ℓ.grid t.1).1),(6,some (pos ℓ.grid t.1).2.1),(7,some 0)] := fun le => by
    refine ⟨p₁.endAt le,?_,?_,?_,trivial⟩ <;> rw [keep le _ (by decide),v.start]
    · exact sp.1
    · exact sp.2.2.2.1
    exact sp.2.2.2.2
  obtain ⟨j,p₂,r₂⟩ := Calculation.move (X) (v.start t) launch_ok r₁ (launch_formula _ _ _)
  have r₂' : (X).reach j 299 [(237,some 1),(234,some (pos ℓ.grid t.1).2.1),(193,some (pos ℓ.grid t.1).1),(235,some 0)] := fun le =>
    ⟨(r₂ le).1,(decided v all le).1 (r₂ le).1,(r₂ le).2⟩
  have r₃ := (X).jump_over (v.start t) plainly r₂'
  simp only [Nat.one_ne_zero,ite_false] at r₃
  obtain ⟨k,p₃,r₄⟩ := Calculation.move (X) (v.start t) on_ok r₃ (on_formula _ _ _)
  have r₄' : (X).reach k 353 [(291,some (if swaps ℓ then 0 else 1)),(234,some (pos ℓ.grid t.1).2.1),(193,some (pos ℓ.grid t.1).1),(235,some 0)] :=
    fun le => ⟨(r₄ le).1,(decided v all le).2.1 (r₄ le).1,(r₄ le).2⟩
  have r₅ := (X).jump_over (v.start t) kept r₄'
  have path := ((p₁.join p₂).join (r₂.cross r₃ (by decide))).join p₃
  have finish {m : Nat} (p : (X).Passage 0 m 0 369) (r : (X).reach m 369
      (coords (mine ℓ t.1 ((pos ℓ.grid t.1).1 - (spot ℓ t.1).1) ((pos ℓ.grid t.1).2.1 - (spot ℓ t.1).2)))) : ∃ i, (X).Passage 0 i 0 372 ∧
      (X).reach i 372 (coords (mine ℓ t.1 ((pos ℓ.grid t.1).1 - (spot ℓ t.1).1) ((pos ℓ.grid t.1).2.1 - (spot ℓ t.1).2))) := by
    obtain ⟨n,q,same⟩ := (X).cross onward (fun le => by rw [(r le).1]; decide)
    exact ⟨n,p.join q,fun le => ⟨q.endAt le,(r (q.le.trans le)).2.transport (same le)⟩⟩
  cases sw : swaps ℓ with
  | false =>
    simp only [sw,Bool.false_eq_true,ite_false,Nat.one_ne_zero] at r₅ r₄'
    refine finish (path.join (r₄.cross r₅ (by decide))) ?_
    have : mine ℓ t.1 ((pos ℓ.grid t.1).1 - (spot ℓ t.1).1) ((pos ℓ.grid t.1).2.1 - (spot ℓ t.1).2) = ((pos ℓ.grid t.1).1,(pos ℓ.grid t.1).2.1) := by
      simp only [mine,sw,tile,spot,Bool.false_eq_true,ite_false,Prod.mk.injEq]
      omega
    rw [this]
    exact r₅
  | true =>
    simp only [sw,ite_true] at r₅ r₄'
    have next : (X).Passage k (k+1) 353 354 := r₄.cross r₅ (by decide)
    obtain ⟨m,p₄,same⟩ := (X).cross fetch (fun le => by rw [(r₅ le).1]; decide)
    have r₆ : (X).reach m 357 [(234,some (pos ℓ.grid t.1).2.1),(193,some (pos ℓ.grid t.1).1),(235,some 0),(292,some 0),(293,some (2^31)),
        (294,some 0),(295,some 2),(296,some (2^31)),(297,some 2)] := fun le => by
      have pc := p₄.endAt le
      exact ⟨pc,(same le _ (by decide)).trans (r₅ (p₄.le.trans le)).2.1,(same le _ (by decide)).trans (r₅ (p₄.le.trans le)).2.2.1,
        (same le _ (by decide)).trans (r₅ (p₄.le.trans le)).2.2.2.1,divider v all (p := 356) (r := 292) (z := 368) (by decide) le (by omega) (by omega)⟩
    obtain ⟨n,p₅,r₇⟩ := Calculation.move (X) (v.start t) swap_ok r₆ (swap_formula _ _ _ _ _ _ _ _ _)
    refine finish (((path.join next).join p₄).join p₅) ?_
    have : mine ℓ t.1 ((pos ℓ.grid t.1).1 - (spot ℓ t.1).1) ((pos ℓ.grid t.1).2.1 - (spot ℓ t.1).2) =
        (2*((pos ℓ.grid t.1).2.1/2) + (pos ℓ.grid t.1).1%2,2*((pos ℓ.grid t.1).1/2) + (pos ℓ.grid t.1).2.1%2) := by
      simp only [mine,sw,tile,spot,ite_true,Prod.mk.injEq]
      omega
    rw [this,coords,pair,← exchange (x := (pos ℓ.grid t.1).1) (by omega) (by omega),← exchange (x := (pos ℓ.grid t.1).2.1) (by omega) (by omega)]
    exact r₇

/-- The first CTA of the cluster a reply names, and the origin when it names none. -/
def corner (raw : Nat) : Nat × Nat := if raw.testBit 64 then (bits raw 0 32,bits raw 32 16) else (0,0)

/-- Its third coordinate, the batch, of which there is one. -/
def batch (raw : Nat) : Nat := if raw.testBit 64 then bits raw 48 16 else 0

omit all in
theorem replied {o : Bool} (role : View.assigned t (who o)) (hi : n ≤ (v.book t).last) (entry : v.entry t ≤ L) :
    ∃ p, A n ≤ p ∧ (X).Passage (A n) p (top o) (probe o) ∧ (∀ k, p ≤ k → k < p+23 → k ≤ L → ((X).st k).pc = probe o+(k-p)) ∧
      p+23 < A (n+1) ∧ (∀ k, p ≤ k → k < p+23 → k ≤ L → Ready Eₜ ((X).st k)) ∧ (v.book t).read n = p+8 ∧
      (X).reach (p+17) (probe o+17) [(low o,some (corner ((v.book t).raw n)).1),(high o,some (corner ((v.book t).raw n)).2),
        (deep o,some (batch ((v.book t).raw n)))] := by
  obtain ⟨p,after,path,pcs,far,ready,value,at_⟩ : ∃ p, A n ≤ p ∧ (X).Passage (A n) p (top o) (probe o) ∧
      (∀ k, p ≤ k → k < p+23 → k ≤ L → ((X).st k).pc = probe o+(k-p)) ∧ p+23 < A (n+1) ∧
      (∀ k, p ≤ k → k < p+23 → k ≤ L → Ready Eₜ ((X).st k)) ∧ (p ≤ L → (v.book t).raw n = (((X).st (p+9)).regs (raw o)).getD 0) ∧
      (v.book t).read n = p+8 := by cases o <;> exact probing v role hi entry
  refine ⟨p,after,path,pcs,far,ready,at_,fun le => ?_⟩
  have act (m : Nat) (hm : m < 17) {g : Guard Nat} {i : Instr Nat} (line : program.body[probe o+m]? = some (g,i)) :=
    effect ((ready (p+m) (by omega) (by omega) (by omega)).valid ((X).step (List.getElem?_eq_getElem (by omega : p+m < L))))
      (Ready.clean (ready (p+m+1) (by omega) (by omega) (by omega)))
      (show (Eₜ).code[((X).st (p+m)).pc]? = some (g,i) by
        rw [pcs (p+m) (by omega) (by omega) (by omega),Nat.add_sub_cancel_left]; exact line)
  obtain ⟨l0,l1,l2,l3,l4,l5,l6,l7⟩ := reply o
  obtain ⟨⟨⟩,first⟩ := (act 9 (by omega) l0).2.2 rfl
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at first
  obtain ⟨x,hx,_,rfl,_,at10⟩ := first
  have eqRaw : (v.book t).raw n = x := by
    rw [value (by omega)]
    rw [show ((X).st (p+9)).regs (raw o) = some x from hx]; rfl
  have a9 : ((X).st (p+9)).regs (raw o) = some x := hx
  have b10 : ((X).st (p+10)).regs (okay o) = some (x.testBit 64).toNat := by
    rw [show p+10 = p+9+1 from rfl,← at10]; simp [TState.set,TState.adv]
  have a10 := ((act 9 (by omega) l0).1 (raw o) (by cases o <;> decide)).trans a9
  have a11 := ((act 10 (by omega) l1).1 (raw o) (by cases o <;> decide)).trans a10
  have b11 := ((act 10 (by omega) l1).1 (okay o) (by cases o <;> decide)).trans b10
  have a12 := ((act 11 (by omega) l2).1 (raw o) (by cases o <;> decide)).trans a11
  have b12 := ((act 11 (by omega) l2).1 (okay o) (by cases o <;> decide)).trans b11
  have a13 := ((act 12 (by omega) l3).1 (raw o) (by cases o <;> decide)).trans a12
  have b13 := ((act 12 (by omega) l3).1 (okay o) (by cases o <;> decide)).trans b12
  have a14 := ((act 13 (by omega) l4).1 (raw o) (by cases o <;> decide)).trans a13
  have b14 := ((act 13 (by omega) l4).1 (okay o) (by cases o <;> decide)).trans b13
  have a15 := ((act 14 (by omega) l5).1 (raw o) (by cases o <;> decide)).trans a14
  have b15 := ((act 14 (by omega) l5).1 (okay o) (by cases o <;> decide)).trans b14
  have gate {s : State} {on : Bool} (h : s.regs (okay o) = some (x.testBit 64).toNat) :
      Guard.eval Eₜ s (some ((okay o),on)) = some (x.testBit 64 == on) := by
    simp only [Guard.eval,TState.val,h]
    cases x.testBit 64 <;> cases on <;> rfl
  rw [eqRaw]
  have pc := pcs (p+17) (by omega) (by omega) le
  rw [Nat.add_sub_cancel_left] at pc
  have c17 : ((X).st (p+17)).regs (low o) = ((X).st (p+15)).regs (low o) :=
    ((act 16 (by omega) l7).1 (low o) (by cases o <;> decide)).trans ((act 15 (by omega) l6).1 (low o) (by cases o <;> decide))
  have d17 : ((X).st (p+17)).regs (high o) = ((X).st (p+16)).regs (high o) := (act 16 (by omega) l7).1 (high o) (by cases o <;> decide)
  have field {s z : State} {r : StepOut Loc} {d q l : Nat} (ok : x.testBit 64 = true) (a : s.regs (raw o) = some x)
      (run : Took Eₜ s (.clcQuery d (.reg (raw o)) 64 (some (q,l))) r z) : z.regs d = some (bits x q l) := by
    obtain ⟨⟨⟩,step⟩ := run
    simp only [Instr.step,TState.val,a,Option.bind_eq_bind,Option.bind_some,ok,guard,ite_true,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at step
    rw [← step.2]; simp [TState.set,TState.adv]
  have zeroed {s z : State} {r : StepOut Loc} {d : Nat} (run : Took Eₜ s (.alu .mov d [.imm 0]) r z) : z.regs d = some 0 := by
    obtain ⟨m,step⟩ := run
    simp [Instr.step,TState.val,AluOp.arity,AluOp.gives,AluOp.unspec,AluOp.apply,guard,Option.bind_eq_some_iff] at step
    obtain ⟨rfl,_,rfl⟩ := step
    simp [TState.set,TState.adv]
  have a16 := ((act 15 (by omega) l6).1 (raw o) (by cases o <;> decide)).trans a15
  have b16 := ((act 15 (by omega) l6).1 (okay o) (by cases o <;> decide)).trans b15
  unfold corner batch
  cases ok : x.testBit 64 with
  | true =>
    rw [ite_eq_left rfl]
    refine ⟨pc,c17.trans (field ok a14 ((act 14 (by omega) l5).2.2 (by rw [gate b14,ok]; rfl))),
      d17.trans (field ok a15 ((act 15 (by omega) l6).2.2 (by rw [gate b15,ok]; rfl))),field ok a16 ((act 16 (by omega) l7).2.2 (by rw [gate b16,ok]; rfl)),trivial⟩
  | false =>
    rw [ite_eq_right (by decide)]
    have c15 := congrFun ((act 14 (by omega) l5).2.1 (by rw [gate b14,ok]; rfl)) (low o)
    have d16 := congrFun ((act 15 (by omega) l6).2.1 (by rw [gate b15,ok]; rfl)) (high o)
    refine ⟨pc,c17.trans (c15.trans (((act 13 (by omega) l4).1 (low o) (by cases o <;> decide)).trans (((act 12 (by omega) l3).1 (low o) (by cases o <;> decide)).trans
        (zeroed ((act 11 (by omega) l2).2.2 (by rw [gate b11,ok]; rfl)))))),
      d17.trans (d16.trans (((act 14 (by omega) l5).1 (high o) (by cases o <;> decide)).trans (((act 13 (by omega) l4).1 (high o) (by cases o <;> decide)).trans
        (zeroed ((act 12 (by omega) l3).2.2 (by rw [gate b12,ok]; rfl)))))),
      (congrFun ((act 16 (by omega) l7).2.1 (by rw [gate b16,ok]; rfl)) (deep o)).trans (((act 15 (by omega) l6).1 (deep o)
        (by cases o <;> decide)).trans (((act 14 (by omega) l5).1 (deep o) (by cases o <;> decide)).trans
          (zeroed ((act 13 (by omega) l4).2.2 (by rw [gate b13,ok]; rfl))))),trivial⟩

/-- A reply a lane has read names a cluster of the grid by its corner, or none. -/
theorem named {o : Bool} (sch : (ℓ.prog program).Scheduled runs) (role : View.assigned t (who o)) (hi : n ≤ (v.book t).last)
    (seen : (v.book t).read n < L) :
    ((corner ((v.book t).raw n)).1 % 2 = 0 ∧ (corner ((v.book t).raw n)).2 % 2 = 0) ∧
      (corner ((v.book t).raw n)).1 < ℓ.grid.1 ∧ (corner ((v.book t).raw n)).2 < ℓ.grid.2.1 ∧ batch ((v.book t).raw n) = 0 := by
  have bounds := pos_lt (e := ℓ.grid) t.1.isLt
  unfold corner batch
  split
  · rename_i ok
    obtain ⟨x,hx⟩ := place_covers h (u := t.1) (t := t) rfl
    have mem : x ∈ readers := reader_iff.mpr (by
      unfold View.assigned at role
      rw [← hx,place_job] at role
      rw [role]; cases o <;> nofun)
    rw [← hx] at hi seen ok ⊢
    have row := List.getElem?_eq_getElem seen
    obtain ⟨y,_,shape⟩ := CLC.load_row v t.1 mem hi row
    rw [shape] at row
    obtain ⟨e,pos⟩ := all (.own (place h t.1 x) ((v.book (place h t.1 x)).read n) 0 0) (by rw [Prog.evAt,ownAt,row]; rfl)
    have offer := CLC.seen v t.1 sch ⟨mem,hi,pos⟩
    obtain ⟨z,yes⟩ := Option.isSome_iff_exists.mp (sch.1 _ _ _ _ offer)
    cases z with
    | none => exact (no_cancel (K := ℓ.clusters) ok yes).elim
    | some C =>
      have c := corner_answer h yes
      have third : bits ((v.book (place h t.1 x)).raw n) 48 16 < ℓ.grid.2.2 := (answer_inside (K := ℓ.clusters) yes).1.2.2
      rw [(grid_bounds h).1] at third
      exact ⟨c.even,c.inside.1,c.inside.2,Nat.lt_one_iff.mp third⟩
  exact ⟨⟨rfl,rfl⟩,by omega,by omega,rfl⟩

omit all in
/-- The CTA's place in its cluster, held in two registers. -/
theorem placed (live : k ≤ L) (lo : 272 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 1853) :
    ((X).st k).regs 212 = some (spot ℓ t.1).1 ∧ ((X).st k).regs 213 = some (spot ℓ t.1).2 := by
  obtain ⟨a₁,a₂,a₃,b₁,b₂,b₃⟩ := places
  have sp := special h t
  refine ⟨(X).calculate (xs := [(spot ℓ t.1).1]) (v.start t) rfl live a₂ a₁ (by omega) hi fun j lt at_ => ?_,
    (X).calculate (xs := [(spot ℓ t.1).2]) (v.start t) rfl live b₂ b₁ (by omega) hi fun j lt at_ => ?_⟩
  · have := Interval.initial (X) a₃ (v.start t) rfl (by omega : j ≤ L) at_.le
    simp [TState.val,this.trans sp.2.1]
  have := Interval.initial (X) b₃ (v.start t) rfl (by omega : j ≤ L) at_.le
  simp [TState.val,this.trans sp.2.2.1]

omit all in
/-- The straight pieces between a reply and the next tile, in either role's registers. -/
theorem moved (o : Bool) {i x y : Nat} :
    ((X).reach i (probe o+17) [(low o,some x),(high o,some y),(deep o,some 0)] →
      ∃ j, (X).Passage i j (probe o+17) (probe o+23) ∧ (X).reach j (probe o+23) [(low o,some x),(high o,some y),(deep o,some 0)]) ∧
    ((X).reach i (probe o+73) [(low o,some x),(high o,some y),(deep o,some 0)] →
      ∃ j, (X).Passage i j (probe o+73) (probe o+74) ∧ (X).reach j (probe o+74) [(low o,some x),(high o,some y),(deep o,some 0)]) ∧
    ((X).reach i (probe o+90) [(low o,some x),(high o,some y),(deep o,some 0),(212,some (spot ℓ t.1).1),(213,some (spot ℓ t.1).2)] →
      ∃ j, (X).Passage i j (probe o+90) (last o) ∧ (X).reach j (last o)
        [(234,some ((AluOp.add 32).apply [y,(spot ℓ t.1).2])),(193,some ((AluOp.add 32).apply [x,(spot ℓ t.1).1])),(235,some 0)]) := by
  refine ⟨fun r => ?_,fun r => ?_,fun r => ?_⟩ <;> cases o
  · exact Calculation.move (X) (v.start t) afterL_ok r (afterL_formula _ _ _)
  · exact Calculation.move (X) (v.start t) after_ok r (after_formula _ _ _)
  · exact Calculation.move (X) (v.start t) onL_ok r (onL_formula _ _ _)
  · exact Calculation.move (X) (v.start t) on'_ok r (on'_formula _ _ _)
  · exact Calculation.move (X) (v.start t) nextL_ok r (nextL_formula _ _ _ _ _)
  exact Calculation.move (X) (v.start t) next_ok r (next_formula _ _ _ _ _)

omit all in
/-- The exchange of the reply's coordinates, for clusters numbered along `N` first. -/
theorem swapped (o : Bool) {i x y : Nat} (hx : x < 2^31) (hy : y < 2^31)
    (r : (X).reach i (probe o+78) [(low o,some x),(high o,some y),(deep o,some 0),(shape o,some 0),(shape o+1,some (2^31)),(shape o+2,some 0),
      (shape o+3,some 2),(shape o+4,some (2^31)),(shape o+5,some 2)]) :
    ∃ j, (X).Passage i j (probe o+78) (probe o+90) ∧
      (X).reach j (probe o+90) [(low o,some (2*(y/2)+x%2)),(high o,some (2*(x/2)+y%2)),(deep o,some 0)] := by
  rw [← Gemm.Output.exchange hx hy,← Gemm.Output.exchange hy hx]
  cases o
  · exact Calculation.move (X) (v.start t) swapL_ok r (swapL_formula _ _ _ _ _ _ _ _ _)
  exact Calculation.move (X) (v.start t) swap'_ok r (swap'_formula _ _ _ _ _ _ _ _ _)

/-- A visit ends with the tile its reply names. -/
theorem turned {o : Bool} (sch : (ℓ.prog program).Scheduled runs) (role : View.assigned t (who o)) (hi : n ≤ (v.book t).last)
    (entry : v.entry t ≤ L) : ∃ j, (X).Passage (A n) j (top o) (last o) ∧
      (X).reach j (last o) (coords (mine ℓ t.1 (corner ((v.book t).raw n)).1 (corner ((v.book t).raw n)).2)) := by
  obtain ⟨p,_,p₁,pcs,_,_,at_,r₁⟩ := replied v role hi entry
  have bounds := grid_bounds h
  have near (le : p+17 ≤ L) := named v all sch role hi (by omega)
  have p₂ : (X).Passage p (p+17) (probe o) (probe o+17) := by
    refine ⟨by omega,by omega,fun k lo hi live => ?_,fun le => (r₁ le).1⟩
    rw [pcs k lo (by omega) live]; omega
  obtain ⟨j,p₃,r₂⟩ := (moved v o (x := (corner ((v.book t).raw n)).1) (y := (corner ((v.book t).raw n)).2)).1 fun le => by
    have r := r₁ le
    rw [(near le).2.2.2] at r
    exact r
  have first (le : j ≤ L) : p+17 ≤ L := p₃.le.trans le
  have r₂' : (X).reach j (probe o+23) [(plainer o,some 1),(low o,some (corner ((v.book t).raw n)).1),(high o,some (corner ((v.book t).raw n)).2),
      (deep o,some 0)] := fun le => ⟨(r₂ le).1,((decided v all le).2.2 o).1 (r₂ le).1,(r₂ le).2⟩
  have r₃ := (X).jump_over (v.start t) (plainly' o) r₂'
  simp only [Nat.one_ne_zero,ite_false] at r₃
  obtain ⟨k,p₄,r₄⟩ := (moved v o).2.1 r₃
  have r₄' : (X).reach k (probe o+74) [(keeper o,some (if swaps ℓ then 0 else 1)),(low o,some (corner ((v.book t).raw n)).1),
      (high o,some (corner ((v.book t).raw n)).2),(deep o,some 0)] := fun le => ⟨(r₄ le).1,((decided v all le).2.2 o).2 (r₄ le).1,(r₄ le).2⟩
  have r₅ := (X).jump_over (v.start t) (kept' o) r₄'
  have path := (((p₁.join p₂).join p₃).join (r₂.cross r₃ (by omega))).join p₄
  have small : spot ℓ t.1 = ((spot ℓ t.1).1,(spot ℓ t.1).2) ∧ (spot ℓ t.1).1 < 2 ∧ (spot ℓ t.1).2 < 2 := by
    refine ⟨rfl,?_,?_⟩ <;> simp only [spot] <;> omega
  have finish {m x y : Nat} (p₅ : (X).Passage (A n) m (top o) (probe o+90)) (r : (X).reach m (probe o+90) [(low o,some x),(high o,some y),(deep o,some 0)])
      (fit : m ≤ L → (x + (spot ℓ t.1).1,y + (spot ℓ t.1).2) = mine ℓ t.1 (corner ((v.book t).raw n)).1 (corner ((v.book t).raw n)).2 ∧
        x < 2^31 ∧ y < 2^31) : ∃ j, (X).Passage (A n) j (top o) (last o) ∧
      (X).reach j (last o) (coords (mine ℓ t.1 (corner ((v.book t).raw n)).1 (corner ((v.book t).raw n)).2)) := by
    have r' : (X).reach m (probe o+90) [(low o,some x),(high o,some y),(deep o,some 0),(212,some (spot ℓ t.1).1),(213,some (spot ℓ t.1).2)] := fun le => by
      obtain ⟨pc,a,b,z,_⟩ := r le
      have near : 545 ≤ probe o ∧ probe o ≤ 1131 := by cases o <;> decide
      obtain ⟨c,d⟩ := placed v le (by omega) (by omega)
      exact ⟨pc,a,b,z,c,d,trivial⟩
    obtain ⟨j,p₆,r₆⟩ := (moved v o).2.2 r'
    refine ⟨j,p₅.join p₆,fun le => ?_⟩
    obtain ⟨eq,hx,hy⟩ := fit (p₆.le.trans le)
    rw [← eq]
    obtain ⟨pc,a,b,z,_⟩ := r₆ le
    refine ⟨pc,a.trans (congrArg some ?_),b.trans (congrArg some ?_),z,trivial⟩ <;> exact Nat.mod_eq_of_lt (by omega)
  cases sw : swaps ℓ with
  | false =>
    simp only [sw,Bool.false_eq_true,ite_false,Nat.one_ne_zero] at r₅ r₄'
    refine finish (path.join (r₄.cross r₅ (by omega))) r₅ fun le => ?_
    have fine := near (first ((p₄.le.trans (Nat.le_succ k)).trans' (Nat.le_succ j) |>.trans le))
    exact ⟨by simp only [mine,sw,tile,Bool.false_eq_true,ite_false],by omega,by omega⟩
  | true =>
    simp only [sw,ite_true] at r₅ r₄'
    have next : (X).Passage k (k+1) (probe o+74) (probe o+75) := r₄.cross r₅ (by omega)
    obtain ⟨m,p₅,same⟩ := (X).cross (fetch' o) (fun le => by rw [(r₅ le).1]; omega)
    have back (le : m ≤ L) : p+17 ≤ L := first (by have := p₄.le; have := p₅.le; omega)
    have r₆ : (X).reach m (probe o+78) [(low o,some (corner ((v.book t).raw n)).1),(high o,some (corner ((v.book t).raw n)).2),(deep o,some 0),(shape o,some 0),
        (shape o+1,some (2^31)),(shape o+2,some 0),(shape o+3,some 2),(shape o+4,some (2^31)),(shape o+5,some 2)] := fun le => by
      have pc := p₅.endAt le
      exact ⟨pc,(same le _ (by simp)).trans (r₅ (p₅.le.trans le)).2.1,(same le _ (by simp)).trans (r₅ (p₅.le.trans le)).2.2.1,
        (same le _ (by simp)).trans (r₅ (p₅.le.trans le)).2.2.2.1,divider v all (p := probe o+77) (r := shape o) (z := probe o+89) (by cases o <;> decide) le (by omega) (by omega)⟩
    by_cases live : m ≤ L
    swap
    · refine finish (m := m+1) (x := 0) (y := 0) (((path.join next).join p₅).join ⟨by omega,by omega,by intros; omega,by omega⟩)
        (fun le => by omega) (fun le => by omega)
    obtain ⟨⟨ex,ey⟩,hx,hy,_⟩ := near (back live)
    obtain ⟨n',p₆,r₇⟩ := swapped v o (by omega) (by omega) r₆
    refine finish (((path.join next).join p₅).join p₆) r₇ fun le => ?_
    refine ⟨?_,by omega,by omega⟩
    simp only [mine,sw,tile,ite_true,Prod.mk.injEq]
    omega

/-- The corner of the cluster worked on at visit `i`: the launch's, then the replies'. -/
def site (v : View h runs G) (t : Thread ℓ) : Nat → Nat × Nat
  | 0 => ((pos ℓ.grid t.1).1 - (spot ℓ t.1).1,(pos ℓ.grid t.1).2.1 - (spot ℓ t.1).2)
  | i+1 => corner ((v.book t).raw i)

omit all in
theorem heads (o : Bool) : (Reader.sites (who o)).header = top o ∧ (Reader.sites (who o)).branch = last o ∧
    (Reader.sites (who o)).first = first o := by cases o <;> exact ⟨rfl,rfl,rfl⟩

theorem current {o : Bool} (sch : (ℓ.prog program).Scheduled runs) (role : View.assigned t (who o)) (hi : i ≤ (v.book t).last) :
    (X).reach (A i) (top o) (coords (mine ℓ t.1 (site v t i).1 (site v t i).2)) := by
  rcases lt_or_ge L (v.entry t) with late|entry
  · exact fun le => absurd (le.trans late.le) (by have := v.lower t i; omega)
  rw [← (heads o).1]
  refine cyclic v (d := who o) (p := last o) (vs := fun i => coords (mine ℓ t.1 (site v t i).1 (site v t i).2)) role ?_
    (fun m hm _ => by rw [(heads o).1]; exact turned v all sch role hm entry) (fun _ => by rw [(heads o).2.1]; exact final o) hi
  intro live
  refine prepare v (d := who o) (vs := fun i => coords (mine ℓ t.1 (site v t i).1 (site v t i).2)) role
    (init := coords (mine ℓ t.1 (site v t 0).1 (site v t 0).2)) ?_ ?_ live
  · intro e
    rw [(heads o).2.2] at e ⊢
    rw [(heads o).1]
    obtain ⟨j,p,same⟩ := (X).cross (enter o) (fun le => by rw [(e le).1]; cases o <;> decide)
    exact ⟨j,p,fun le => ⟨p.endAt le,(e (p.le.trans le)).2.transport (same le)⟩⟩
  rintro k rfl le _
  obtain ⟨m,p,r⟩ := launched v all (t := t)
  obtain ⟨q,g⟩ := (v.log t).chose
  have index : v.entry t = q+way o := by
    have := g.index
    unfold View.assigned at role
    rw [role] at this
    cases o <;> exact this
  obtain rfl : m = q := p.first g.head (by omega)
  obtain ⟨pc,here⟩ := r (by omega)
  rw [index]
  exact here.transport (leaves.keep (away (way o) (by cases o <;> decide)) pc (by omega))

/-- The corner of a visit's cluster is a pair of even places of the grid. -/
theorem sited {o : Bool} (sch : (ℓ.prog program).Scheduled runs) (role : View.assigned t (who o)) (hi : i ≤ (v.book t).last) (live : A i ≤ L) :
    ((site v t i).1%2 = 0 ∧ (site v t i).2%2 = 0) ∧ (site v t i).1 < ℓ.grid.1 ∧ (site v t i).2 < ℓ.grid.2.1 := by
  cases i with
  | zero =>
    have c := corner_cta h t.1.isLt
    exact ⟨c.even,c.inside⟩
  | succ i =>
    have entry := (v.lower t (i+1)).trans live
    refine (fun x => ⟨x.1,x.2.1,x.2.2.1⟩) (named v all sch role (n := i) (by omega) ?_)
    have := (v.answer_span t role (by omega : i ≤ _) entry).2
    unfold Journal.ack Journal.release at this
    obtain ⟨_,_,_,_,far,_,_,at_⟩ := probing v role (by omega : i ≤ _) entry
    omega

/-- **The tile's bounds**: the output has a half tile at every place a warp works on. -/
theorem bounded {o : Bool} (sch : (ℓ.prog program).Scheduled runs) (role : View.assigned t (who o)) (hi : i ≤ (v.book t).last) (live : A i ≤ L) :
    (mine ℓ t.1 (site v t i).1 (site v t i).2).1 < 2*tilesM (M ℓ) ∧ (mine ℓ t.1 (site v t i).1 (site v t i).2).2 < 2*tilesN (N ℓ) := by
  have grid : if swaps ℓ then ℓ.grid.1 = 2*tilesN (N ℓ) ∧ ℓ.grid.2.1 = 2*tilesM (M ℓ)
      else ℓ.grid.1 = 2*tilesM (M ℓ) ∧ ℓ.grid.2.1 = 2*tilesN (N ℓ) := by
    rw [h.grid]; unfold hostGrid swaps
    split <;> exact ⟨rfl,rfl⟩
  have place : (spot ℓ t.1).1 < 2 ∧ (spot ℓ t.1).2 < 2 := ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
  have inside := sited v all sch role hi live
  simp only [mine,tile]
  cases sw : swaps ℓ <;> rw [sw] at grid <;> simp only [Bool.false_eq_true,ite_true,ite_false] at grid ⊢ <;> omega

/-- So the tile's numbers are small. -/
theorem small {o : Bool} (sch : (ℓ.prog program).Scheduled runs) (role : View.assigned t (who o)) (hi : i ≤ (v.book t).last) (live : A i ≤ L) :
    (mine ℓ t.1 (site v t i).1 (site v t i).2).1 < 2^24 ∧ (mine ℓ t.1 (site v t i).1 (site v t i).2).2 < 2^24 := by
  have fit := bounded v all sch role hi live
  obtain ⟨_,hm,_,hn,_⟩ := h.sizes
  unfold tilesM tilesN at fit
  exact ⟨by omega,by omega⟩

/-- The two registers hold the visit's tile until the visit replaces it. -/
theorem holding {o : Bool} (sch : (ℓ.prog program).Scheduled runs) (role : View.assigned t (who o)) (hi : i ≤ (v.book t).last)
    (lo : A i ≤ k) (up : k < A (i+1)) (live : k ≤ L) (pc : ((X).st k).pc < renew o) :
    Has ((X).st k) (pair (mine ℓ t.1 (site v t i).1 (site v t i).2)) := by
  have has := (current v all sch role hi (lo.trans live)).2
  have keep := View.Within.keeps v ⟨hi,lo,up⟩ role live (ds := [234,193]) (by rw [(heads o).1]; exact during o) (by rw [(heads o).2.1]; exact ending o) pc
  exact ⟨(keep 234 (by simp)).trans has.1,(keep 193 (by simp)).trans has.2.1,trivial⟩

/-- And the third its 0, until the visit sets it again. -/
theorem flat {o : Bool} (sch : (ℓ.prog program).Scheduled runs) (role : View.assigned t (who o)) (hi : i ≤ (v.book t).last)
    (lo : A i ≤ k) (up : k < A (i+1)) (live : k ≤ L) (pc : ((X).st k).pc < spend o) : ((X).st k).regs 235 = some 0 :=
  (View.Within.keeps v ⟨hi,lo,up⟩ role live (ds := [235]) (by rw [(heads o).1]; exact (level o).1) (by rw [(heads o).2.1]; exact (level o).2) pc 235
    (by simp)).trans (current v all sch role hi (lo.trans live)).2.2.2.1

end Lachesis.Gemm.Defined.Tile
