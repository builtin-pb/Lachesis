import Proofs.Snapshot.Fp8Gemm.Confined
import Proofs.Snapshot.Fp8Gemm.Output.Same
import Proofs.Kit.Input

/-! # Global and parameter memory are settled

Outside shared memory the kernel reads its parameters, its scales and, through the loads' copies, its two matrices, and
it writes only the output, by the strips' copies. The inputs hold values and share no byte with the output. Two copies
that write one byte ship the same strip of the same visit, one for each lane that ships, and write the same number. -/
namespace Lachesis.Gemm.Output
open Front Project Flow Named Traffic
open Defined.Tile (mine site)

set_option maxRecDepth 64000

/-- The lines that can reach global or parameter memory. -/
def outward : Instr Nat → Bool
  | .prefetchMap .. | .ld _ (.sp .param) .. | .ld _ (.sp .global) .. | .cpBulk (.sp .global) .. => true
  | .cpBulk .cluster (.sp .global) _ _ (.tile [_]) (some _) _ true => true
  | _ => false

theorem outward_cases {i : Instr Nat} (h : outward i = true) : (∃ a, i = .prefetchMap a) ∨ (∃ q k ds a, i = .ld q (.sp .param) k ds a) ∨
    (∃ q k ds a, i = .ld q (.sp .global) k ds a) ∨ (∃ sw dst src sz mb cm g, i = .cpBulk (.sp .global) sw dst src sz mb cm g) ∨
    ∃ dst src cs mb cm, i = .cpBulk .cluster (.sp .global) dst src (.tile [cs]) (some mb) cm true := by
  unfold outward at h
  split at h <;> first | contradiction | simp

set_option maxHeartbeats 4000000 in
theorem outward_ok : program.body.all (fun l => confined l.2 || outward l.2) = true := by by_reduction

/-- The variables outside shared memory: the parameter block. -/
noncomputable def params : List Var := program.V.vars.filter (·.space != .shared)

theorem held_param : ∀ q ∈ params, q.space = .param := by
  have : params.all (·.space == .param) = true := by unfold params; decide +kernel
  exact fun q hq => by simpa using List.all_eq_true.mp this q hq

private theorem chosen {p : Prop} {d : Decidable p} {v w : Nat} (h : (if p then some v else none) = some w) :
    p ∧ v = w := by
  by_cases yes : p <;> simp_all

/-- A copy through an operand's map stays in the operand. -/
theorem operand_bytes {b rows k box : Nat} {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)}
    (h : (operand b rows k box).bytes cs sh = some ps) {n m : Nat} (mem : (some n,m) ∈ ps) : b ≤ n ∧ n < b + rows*k := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (Tmap.bytes_ok h).2
  simp only [Tmap.bytes,operand,List.head?_cons,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at h
  obtain ⟨_,-,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [List.modifyHead_cons,Nat.cast_one,Int.ediv_one] at h
  obtain ⟨_,-,h⟩ := Option.bind_eq_some_iff.mp h
  rw [← Option.some.inj h] at mem
  obtain ⟨⟨q,i⟩,hq,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  have here := List.fst_mem_of_mem_zipIdx hq
  simp only [List.foldr_cons,List.foldr_nil,List.mem_flatMap,List.mem_singleton,List.mem_map,List.mem_range] at here
  obtain ⟨_,⟨_,⟨_,rfl,k',hk,rfl⟩,j,hj,rfl⟩,i,hi,rfl⟩ := here
  obtain ⟨g,hg,eq'⟩ := Option.map_eq_some_iff.mp (Prod.mk.inj eq).1
  obtain ⟨test,rfl⟩ := chosen hg
  simp only [List.zip_cons_cons,List.zip_nil_right,List.map_cons,List.map_nil,List.all_cons,List.all_nil,Bool.and_true,
    Bool.and_eq_true,decide_eq_true_eq,Nat.mul_one,List.sum_cons,List.sum_nil,Nat.mul_zero,Nat.add_zero] at test eq'
  have he : e < 1 := by simpa using he
  obtain ⟨p,hp⟩ := Int.eq_ofNat_of_zero_le test.1.1
  obtain ⟨r,hr⟩ := Int.eq_ofNat_of_zero_le test.2.1.1
  rw [hp] at test eq'
  rw [hr] at test eq'
  have in₁ : p < k := by omega
  have in₂ : r < rows := by omega
  have := Nat.mul_le_mul_right k (show r+1 ≤ rows from in₂)
  rw [Nat.succ_mul] at this
  simp only [Int.toNat_natCast] at eq'
  omega

section
variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G}
  {t : Thread ℓ} {i j k s : Nat} {e : E} {l : Loc} (w : Whole v)
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- The byte of an element of the output, by the half tile, the strip and the place in it. -/
def cellAt (ℓ : KLaunch) (c : Nat) (z : Nat × Nat) (s x y e : Nat) : Nat :=
  c + (128*z.2+32*s+x)*2 + (128*z.1+y)*(2*N ℓ) + e

/-- Its address determines them. -/
theorem cell_inj {z z' : Nat × Nat} {s' x y e x' y' e' : Nat} (hs : s < 4 ∧ s' < 4) (hx : x < 32 ∧ x' < 32) (hy : y < 128 ∧ y' < 128)
    (he : e < 2 ∧ e' < 2) (inside : 128*z.2+32*s+x < N ℓ ∧ 128*z'.2+32*s'+x' < N ℓ)
    (eq : cellAt ℓ c z s x y e = cellAt ℓ c z' s' x' y' e') : z = z' ∧ s = s' := by
  unfold cellAt at eq
  have two := digits (m := 128*z.1+y) (n := 128*z'.1+y') (p := (128*z.2+32*s+x)*2+e) (q := (128*z'.2+32*s'+x')*2+e') (D := 2*N ℓ)
    (by omega) (by omega) (by omega)
  have : z.1 = z'.1 ∧ z.2 = z'.2 ∧ s = s' := by omega
  exact ⟨Prod.ext this.1 this.2.1,this.2.2⟩

/-- An address of the host's inputs: its byte holds a value and is none of the output's. -/
def Input (ℓ : KLaunch) (c n : Nat) : Prop := Held ℓ program n ∧ (n < c ∨ c + 2*M ℓ*N ℓ ≤ n)

omit w in
theorem rowScale (h : Host ℓ program a b c) {n : Nat} (hn : n < 4*scalesA ℓ) : Input ℓ c (word ℓ 1280 8 + n) :=
  ⟨h.inputs.2.2.2.2.1 n hn,by have := h.output.2.2.2.2.1; omega⟩
omit w in
theorem columnScale (h : Host ℓ program a b c) {n : Nat} (hn : n < 4*scalesB ℓ) : Input ℓ c (word ℓ 1296 8 + n) :=
  ⟨h.inputs.2.2.2.2.2 n hn,by have := h.output.2.2.2.2.2; omega⟩

/-- The write of a strip's copy to a byte of the output, in the half tile of the copy's visit. -/
structure Sent (v : View h runs G) (e : E) (t : Thread ℓ) (i s : Nat) (l : Loc) : Prop where
  small : s < 4
  pc : ((v.run t).st i).pc = shipPC s
  live : i < (runs t).length
  name : v.name e = .unit t i 0 1
  ev : ∃ f ld rd, G.ev e = .unit f ⟨ld,.copy rd⟩
  four : 4 ≤ t.2.val/32
  cell : ∃ n z x y o, v.Within t n i ∧ mine ℓ t.1 (site v t n).1 (site v t n).2 = z ∧ x < 32 ∧ y < 128 ∧ o < 2 ∧ 128*z.2+32*s+x < N ℓ ∧
    128*z.1+y < M ℓ ∧ ℓ.allocLoc 1 (cellAt ℓ c z s x y o) = some l

/-- A byte the kernel only reads: an input's or a parameter's. -/
def ReadOnly (ℓ : KLaunch) (c : Nat) (l : Loc) : Prop :=
  (∃ n, ℓ.allocLoc 1 n = some l ∧ Input ℓ c n) ∨ ∃ q ∈ params, ∃ m, l = .byte q.name none m

omit w in
/-- The record of an access. -/
theorem touching (mem : G.IsMemOp e) (ni : ¬G.IsInit e) (at_ : G.In e l) :
    ∃ t i r w, (v.name e).record = some (t,i) ∧ (runs t)[i]? = some r ∧ Touch r l w ∧ (w = true ↔ G.Writes e) := by
  cases he : G.ev e with
  | init l' x => exact (ni ⟨_,_,he⟩).elim
  | own t rec k x =>
    obtain ⟨i,m,r,st,rfl,pos,row,hs,hm⟩ := located_own v.index.atName he
    cases x with
    | acc x =>
      refine ⟨t,i,r,x.op.writes,by rw [pos]; rfl,row,.own (List.mem_of_getElem? hs) (List.mem_of_getElem? hm)
        (by simpa only [Exec.In,Exec.fp,he,Ev.fp] using at_) rfl,?_⟩
      simp only [Exec.Writes,he,Exec.acc?,Option.any,Warp.writes_mapR]
    | _ => simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,he] at mem
  | unit f x =>
    obtain ⟨t,i,u,m,r,x',pos,row,there,issue,eq⟩ := Prog.unit_name v.index.atName he
    obtain ⟨us,hu,hm⟩ := Option.bind_eq_some_iff.mp there
    have both := Access.mk.inj eq
    have wr := congrArg Op.writes both.2
    rw [Warp.writes_mapR,Warp.writes_mapR] at wr
    refine ⟨t,i,r,x'.op.writes,by rw [pos]; rfl,row,.unit (List.mem_of_getElem? hu) (List.mem_of_getElem? hm)
      (by rw [← both.1]; simpa only [Exec.In,Exec.fp,he] using at_) rfl,?_⟩
    simp only [Exec.Writes,he,Exec.acc?,Option.any,wr]

omit w in
/-- A strip's copy reads the strip and writes the output. -/
theorem ship_record {ls ld : List Loc} {x : Val} {wr : Bool} (hit : Touch (storeRec ls ld x) l wr) :
    wr = false ∧ l ∈ ls ∨ wr = true ∧ l ∈ ld := by
  cases hit with
  | own hs ha => cases List.mem_singleton.mp hs; simp at ha
  | unit hu ha m p =>
    cases List.mem_singleton.mp hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact .inl ⟨p.symm,m⟩
    exact .inr ⟨p.symm,m⟩

omit w in
/-- The event of that write. -/
theorem sent_event {ls ld : List Loc} {x : Val} (pos : (v.name e).record = some (t,i)) (row : (runs t)[i]? = some (storeRec ls ld x))
    (wr : G.Writes e) : v.name e = .unit t i 0 1 ∧ ∃ f rd, G.ev e = .unit f ⟨ld,.copy rd⟩ := by
  cases he : G.ev e with
  | init l' x =>
    have := v.index.atName e
    rw [he] at this
    cases hn : v.name e <;> rw [hn] at pos this <;> simp [Name.record,Prog.evAt,Event.mapE,Option.map_eq_some_iff,Option.bind_eq_some_iff] at pos this
  | own t' rec k y =>
    obtain ⟨i',m,r,st,rfl,pos',row',hs,hm⟩ := located_own v.index.atName he
    rw [pos'] at pos
    cases pos
    cases row.symm.trans row'
    match k with
    | 0 =>
      cases Option.some.inj hs
      match m with
      | 0 => cases Option.some.inj hm; simp [Exec.Writes,Exec.acc?,he] at wr
      | m+1 => simp at hm
    | k+1 => simp [storeRec] at hs
  | unit f y =>
    obtain ⟨t',i',u,m,r,x',pos',row',there,issue,eq⟩ := Prog.unit_name v.index.atName he
    rw [pos'] at pos
    cases pos
    cases row.symm.trans row'
    obtain ⟨us,hu,hm⟩ := Option.bind_eq_some_iff.mp there
    match u with
    | u+1 => simp [storeRec] at hu
    | 0 =>
      cases Option.some.inj hu
      match m with
      | 0 =>
        cases Option.some.inj hm
        have := congrArg Op.writes (Access.mk.inj eq).2
        rw [Warp.writes_mapR,Warp.writes_mapR] at this
        have wr' : y.op.writes = true := by simpa only [Exec.Writes,he,Exec.acc?,Option.any] using wr
        rw [this] at wr'
        cases wr'
      | 1 =>
        cases Option.some.inj hm
        obtain ⟨rd,rfl,_⟩ := Access.mapR_copy eq
        exact ⟨pos',f,rd,rfl⟩
      | m+2 => simp at hm

omit w in
/-- A load's record only reads, in its own thread. -/
theorem loaded_only {q : Strength Rd} {sp : Win} {z : Nat} {ds : List Nat} {ad : Src Nat} {s s' : State} {r : StepOut Loc} {wr : Bool}
    (hit : Touch r l wr) (run : Took Eₜ s (.ld q sp z ds ad) r s') : wr = false ∧ Inspects r l := by
  have pure : wr = false := by
    cases wr with
    | false => rfl
    | true => exact (Touch.load_only run hit).elim
  subst wr
  refine ⟨rfl,?_⟩
  cases hit with
  | own hs ha m p => exact ⟨_,hs,_,ha,m,p⟩
  | unit hu => rw [unitless rfl run] at hu; cases hu

include w

/-- **Every access outside shared memory** is a strip's copy writing the output, or a read of an input or a parameter. -/
theorem Whole.outer_access (mem : G.IsMemOp e) (ni : ¬G.IsInit e) (at_ : G.In e l) (out : Outer l) :
    (∃ t i s, Sent v e t i s l) ∨ ¬G.Writes e ∧ ReadOnly ℓ c l := by
  obtain ⟨t,i,r,wr,pos,row,hit,same⟩ := touching (v := v) mem ni at_
  have live := (List.getElem?_eq_some_iff.mp row).1
  have ne : r ≠ ⟨[],[]⟩ := by rintro rfl; cases hit <;> simp_all
  obtain ⟨g,op,line,_,run⟩ := hit.issued ((v.run t).step row)
  have site' : program.body[((v.run t).st i).pc]? = some (g,op) := line
  have pass := List.all_eq_true.mp outward_ok _ (List.mem_of_getElem? site')
  rw [hit.confined out run,Bool.false_or] at pass
  rcases outward_cases pass with ⟨_,rfl⟩|⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩|⟨_,_,_,_,_,_,_,rfl⟩|⟨_,_,_,_,_,rfl⟩
  · -- a map's prefetch touches nothing
    obtain ⟨⟨⟩,step⟩ := run
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,rfl,_⟩ := step
    cases hit <;> contradiction
  · -- a parameter
    obtain ⟨pure,read⟩ := loaded_only hit run
    obtain ⟨_,_,_,_,_,_,_,loc⟩ := read.load run
    exact .inr ⟨by rw [← same,pure]; decide,.inr (by
      obtain ⟨q,hq,_,eq⟩ := KLaunch.param_locate ℓ (ps := params) rfl loc
      exact ⟨q,hq,_,eq⟩)⟩
  · -- a scale
    obtain ⟨pure,read⟩ := loaded_only hit run
    obtain ⟨_,val,pointer,m,hm,d,hd,loc⟩ := read.load run
    obtain ⟨four,j,at_⟩ := w.visit row ne (by rcases Defined.Scale.located v site' with e|e|e|⟨_,_,e⟩ <;> omega)
      (by rcases Defined.Scale.located v site' with e|e|e|⟨_,_,e⟩ <;> omega)
    obtain ⟨rfl,⟨_,rfl⟩,x,n,m',val',lt,base⟩ := Defined.Scale.aimed v w.total live.le (w.ready live.le) (w.clean live) w.sch (Cells.epilogue h four) at_ site'
    obtain rfl : m = 0 := by simpa using hm
    cases pointer.symm.trans val'
    have input : Input ℓ c (x+4*n+d) := by
      rw [Nat.add_assoc]
      rcases base with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact rowScale h (by omega)
      exact columnScale h (by omega)
    refine .inr ⟨by rw [← same,pure]; decide,.inl ⟨_,?_,input⟩⟩
    have loc := KDecoded.global_alloc (ps := params) rfl held_param loc
    obtain ⟨l',hl⟩ : ∃ l', ℓ.allocLoc 1 (x+4*n+d) = some l' := by
      have := input.1
      unfold Held at this
      cases eq : ℓ.allocLoc 1 (x+4*n+d) with
      | none => rw [eq] at this; simp at this
      | some l' => exact ⟨l',rfl⟩
    obtain ⟨_,A,hA,lo,hi,_⟩ := allocLoc_byte hl
    have small := h.admits.2.2.2.2.1 A (List.mem_of_getElem? hA)
    rw [Nat.zero_mul,Nat.add_zero,Nat.mod_eq_of_lt (by omega)] at loc
    exact loc
  · -- a strip's copy
    obtain ⟨s,hs,hp,ps,ls,ld,val,rfl,bytes,hls,hld⟩ := ship h (v.run t) (v.start t) live.le site' run
    have at_' : 1226 ≤ ((v.run t).st i).pc ∧ ((v.run t).st i).pc ≤ 1845 := by rw [hp]; clear * - hs; interval_cases s <;> decide
    rcases ship_record hit with ⟨rfl,mem'⟩|⟨rfl,mem'⟩
    · obtain ⟨j,rfl,_⟩ := taken (t := t.2) h hs bytes hls mem'
      rcases out with ⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,_,_,h⟩ <;> cases h
    obtain ⟨four,j,at_⟩ := w.visit row ne (by omega) (by omega)
    refine .inl ⟨t,i,s,hs,hp,live,?_,?_,four,j,mine ℓ t.1 (site v t j).1 (site v t j).2,?_⟩
    · exact (sent_event (v := v) pos row (same.mp rfl)).1
    · obtain ⟨f,rd,ev⟩ := (sent_event (v := v) pos row (same.mp rfl)).2
      exact ⟨f,ld,rd,ev⟩
    obtain ⟨n,part,loc⟩ := mapM_mem hld _ mem'
    obtain ⟨⟨g',m⟩,inP,eq⟩ := List.mem_filterMap.mp part
    replace eq : g' = some n := eq
    subst g'
    have small := Defined.Tile.small (o := true) v w.total w.sch (Cells.epilogue h four) at_.bound (at_.lo.trans live.le)
    obtain ⟨col,row,flat⟩ := w.strip_corner four at_ live rfl hs hp
    generalize mine ℓ t.1 (site v t j).1 (site v t j).2 = z at *
    have num {r x : Nat} (reg : ((v.run t).st i).regs r = some x) (small : x < 2^31) :
        toInt 32 (TState.num (ℓ.env program t.1 t.2) ((v.run t).st i) (.reg r)) = x := by
      rw [show TState.num (ℓ.env program t.1 t.2) ((v.run t).st i) (.reg r) = x from TState.num_of_val reg]
      unfold toInt; split <;> omega
    simp only [List.map_cons,List.map_nil] at bytes
    rw [num col (by omega),num row (by omega),num flat (by decide)] at bytes
    obtain ⟨x,y,o,hx,hy,ho,inx,iny,rfl⟩ := (pair bytes (by unfold base strip PTX.ctaSharedWindow; omega) inP).2 _ rfl
    refine ⟨x,y,o,at_,rfl,hx,hy,ho,by omega,by omega,?_⟩
    have loc := KDecoded.global_alloc (ps := params) rfl held_param loc
    rw [← loc]; congr 1
  -- an input stage's copy
  obtain ⟨_,dd,m,hm,_,hd,hs,hb,hc,map⟩ := intent h (v.run t) (v.start t) live.le site'
  cases hit with
  | own st' ha =>
    rw [(tensorIssues run).1] at st'
    cases List.mem_singleton.mp st'
    simp at ha
  | unit hu ha mem' p =>
  obtain ⟨u,hu⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨win,ad,dest,_,ps,ls,ld,lf,tg,lm,x,z,bytes,global,data,fill,_,bar,rfl⟩ := placedPacket run hd hs hb hc map hu
  have windows : win = .cluster := (Warp.dests_win _ (List.mem_of_getElem? dest)).elim id id
  subst win
  have shut {al a : Nat} (hit : (ℓ.env program t.1 t.2).locate .cluster al a = some l) : False :=
    inner_window (ℓ := ℓ) (d := program) (c := t.1) (t := t.2) (w := .cluster) (by decide) hit out
  have land {f : Option Nat × Nat → Bool} {out' : List Loc}
      (hit : (ps.filter f).mapM (fun p => (ad p.2).bind ((ℓ.env program t.1 t.2).locate .cluster 1)) = some out') (mem : l ∈ out') : False := by
    obtain ⟨_,_,loc⟩ := mapM_mem hit _ mem
    obtain ⟨_,_,loc⟩ := Option.bind_eq_some_iff.mp loc
    exact shut loc
  simp only [List.nil_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with (rfl|rfl|rfl)|ha
  · obtain ⟨n,part,loc⟩ := mapM_mem global _ mem'
    have loc := KDecoded.global_alloc (ps := params) rfl held_param loc
    obtain ⟨⟨g',m'⟩,inP,eq⟩ := List.mem_filterMap.mp part
    replace eq : g' = some n := eq
    subst g'
    refine .inr ⟨by rw [← same,← p]; simp [Op.writes],.inl ⟨n,loc,?_⟩⟩
    have ins := h.inputs
    have outs := h.output
    cases dd with
    | A _ =>
      obtain ⟨lo,hi⟩ := operand_bytes bytes inP
      refine ⟨by have := ins.2.2.1 (n-a) (by omega); rwa [Nat.add_sub_cancel' lo] at this,?_⟩
      have := outs.2.2.1; omega
    | B =>
      obtain ⟨lo,hi⟩ := operand_bytes bytes inP
      have : N ℓ * K ℓ = K ℓ * N ℓ := Nat.mul_comm _ _
      refine ⟨by have := ins.2.2.2.1 (n-b) (by omega); rwa [Nat.add_sub_cancel' lo] at this,?_⟩
      have := outs.2.2.2.1; omega
  · exact (land data mem').elim
  · unfold Env.mbar Env.bytes at bar
    obtain ⟨_,_,find⟩ := Option.bind_eq_some_iff.mp bar
    obtain ⟨_,_,loc⟩ := mapM_mem find _ mem'
    exact (shut loc).elim
  split at ha <;> simp at ha
  subst ha
  exact (land fill mem').elim

omit w in
/-- A parameter's byte starts as the launch's. -/
theorem param_value {q : Var} (hq : q ∈ params) (m : Nat) : ℓ.init program (.byte q.name none m) ≠ .leftover := by
  simp only [KLaunch.init,Loc.init]
  split
  · simp
  split
  · simp
  rename_i none' 
  have := List.find?_eq_none.mp none' q (List.mem_filter.mp hq).1
  simp at this

omit w in
/-- A strip's copy writes no byte of an input or a parameter. -/
theorem Sent.apart (se : Sent v e t i s l) (ro : ReadOnly ℓ c l) : False := by
  obtain ⟨_,z,x,y,o,-,-,hx,hy,ho,inx,iny,loc⟩ := se.cell
  rcases ro with ⟨n,loc',input⟩|⟨q,_,m,rfl⟩
  · obtain rfl := KLaunch.allocLoc_inj loc loc'
    have := input.2
    unfold cellAt at this
    have := Nat.mul_le_mul_right (2*N ℓ) (show 128*z.1+y+1 ≤ M ℓ from iny)
    rw [Nat.succ_mul] at this
    have : M ℓ*(2*N ℓ) = 2*M ℓ*N ℓ := by ring
    omega
  obtain ⟨_,_,_,_,_,bad⟩ := allocLoc_byte loc
  cases bad

/-- Two copies that write one byte ship one strip of one visit. -/
theorem Whole.same_place {e' : E} {t' : Thread ℓ} {i' s' : Nat} (p : Sent v e t i s l) (q : Sent v e' t' i' s' l) :
    t.1 = t'.1 ∧ s = s' ∧ ∃ n z, v.Within t n i ∧ v.Within t' n i' ∧ mine ℓ t.1 (site v t n).1 (site v t n).2 = z ∧
      mine ℓ t'.1 (site v t' n).1 (site v t' n).2 = z := by
  obtain ⟨n,_,a₁,b₁,o₁,at_,rfl,h₁,h₂,h₃,in₁,-,loc⟩ := p.cell
  obtain ⟨n',_,a₂,b₂,o₂,at',rfl,g₁,g₂,g₃,in₂,-,loc'⟩ := q.cell
  obtain ⟨same,rfl⟩ := cell_inj ⟨p.small,q.small⟩ ⟨h₁,g₁⟩ ⟨h₂,g₂⟩ ⟨h₃,g₃⟩ ⟨in₁,in₂⟩ (KLaunch.allocLoc_inj loc loc')
  obtain ⟨cta,rfl⟩ := w.same_visit (Cells.epilogue h p.four) (Cells.epilogue h q.four) at_ p.live at' q.live same
  exact ⟨cta,rfl,n,_,at_,at',rfl,same.symm⟩

/-- **Two copies that write one byte write the same number.** -/
theorem Whole.same_write {e' : E} {t' : Thread ℓ} {i' s' : Nat} (p : Sent v e t i s l) (q : Sent v e' t' i' s' l) :
    G.SameWrite e e' := by
  obtain ⟨cta,rfl,n,z,at_,at',tile,tile'⟩ := w.same_place p q
  obtain ⟨rd,wr,f,ps,ls,ld,nw,sh,fp,ev,bytes,hls,hld⟩ := w.shipment p.small p.live p.pc
  obtain ⟨rd',wr',f',ps',ls',ld',nw',sh',fp',ev',bytes',hls',hld'⟩ := w.shipment q.small q.live q.pc
  obtain rfl : wr = e := v.index.inj (nw.trans p.name.symm)
  obtain rfl : wr' = e' := v.index.inj (nw'.trans q.name.symm)
  -- one footprint
  obtain ⟨a₁,a₂,a₃⟩ := w.strip_corner p.four at_ p.live tile p.small p.pc
  obtain ⟨b₁,b₂,b₃⟩ := w.strip_corner q.four at' q.live tile' q.small q.pc
  have num {t : Thread ℓ} {i r x : Nat} (reg : ((v.run t).st i).regs r = some x) :
      TState.num (ℓ.env program t.1 t.2) ((v.run t).st i) (.reg r) = x := TState.num_of_val reg
  simp only [List.map_cons,List.map_nil] at bytes bytes'
  rw [num a₁,num a₂,num a₃] at bytes
  rw [num b₁,num b₂,num b₃,← cta] at bytes'
  cases bytes.symm.trans bytes'
  rw [one_memory cta (.inl rfl)] at hls'
  rw [one_memory cta (.inr rfl)] at hld'
  cases hls.symm.trans hls'
  cases hld.symm.trans hld'
  -- one number
  have turn : used runs t i = used runs t' i' := by
    rw [(w.turned p.live).2,(w.turned q.live).2,p.pc,q.pc,visit_laps (Cells.epilogue h p.four) at_ p.live.le,
      visit_laps (Cells.epilogue h q.four) at' q.live.le]
  have reads {x : E} {t : Thread ℓ} {i : Nat} (sh : Shipping v x t i s) : G.Reads x := by
    obtain ⟨_,_,_,ex,_⟩ := sh.ev
    simp [Exec.Reads,Exec.acc?,ex,Op.reads]
  obtain ⟨m,hm,hm'⟩ := same_number v.admitted (reads sh) (reads sh') (fp.trans fp'.symm) (fun l hl => by
      obtain ⟨_,_,_,ex,_,inside⟩ := sh.ev
      rw [Exec.fp,ex] at hl
      obtain ⟨j,rfl,_⟩ := inside l hl
      rw [v.index.part.events.space]; rfl) (fun _ _ _ rf rf' => (w.one_source sh sh' cta turn rf rf').1) (fun _ _ rf => (w.one_source sh sh rfl rfl rf rf).2)
  have only {x f r : E} {ld : List Loc} (ev : G.ev x = .unit f ⟨ld,.copy r⟩) : G.WriteOnly x ∧ G.fp x = ld ∧ G.wv x = G.rv r := by
    simp [Exec.WriteOnly,Exec.Writes,Exec.Reads,Exec.acc?,Exec.fp,Exec.wv,ev,Op.reads,Op.writes]
  obtain ⟨o,g,val⟩ := only ev
  obtain ⟨o',g',val'⟩ := only ev'
  refine ⟨o,o',g.trans g'.symm,by rw [val,val',hm,hm'],?_⟩
  rw [val,hm]

/-- **Global and parameter memory are settled.** -/
theorem Whole.outer (out : Outer l) : Settled G l := by
  constructor
  · rintro ⟨x,y,wx,my,nx,ny,ax,ay,-,-,-,-,differ⟩
    rcases w.outer_access (.inr wx) nx ax out with ⟨t,i,s,p⟩|⟨no,_⟩
    swap; · exact no wx
    rcases w.outer_access my ny ay out with ⟨t',i',s',q⟩|⟨_,ro⟩
    · exact differ (w.same_write p q)
    exact p.apart ro
  intro x y rf _ left
  obtain ⟨wx,ry,ax,ay⟩ := v.admitted.wf.rf_wf _ _ _ rf
  have ny : ¬G.IsInit y := by rintro ⟨_,_,ey⟩; simp [Exec.Reads,Exec.acc?,ey] at ry
  rcases w.outer_access (.inl ry) ny ay out with ⟨t,i,s,p⟩|⟨_,ro⟩
  · obtain ⟨f,ld,rd,ev⟩ := p.ev
    simp [Exec.Reads,Exec.acc?,ev,Op.reads] at ry
  by_cases nx : G.IsInit x
  · obtain ⟨l',val,ex⟩ := nx
    simp only [Exec.In,Exec.fp,ex,List.mem_singleton] at ax
    subst l'
    have value := v.index.part.events.initial_value ex
    rw [Exec.wv,ex] at left
    replace left : val = .leftover := left
    rw [value] at left
    rcases ro with ⟨n,loc,input⟩|⟨q,hq,m,rfl⟩
    · have := input.1
      unfold Held at this
      rw [loc] at this
      simp only [Option.any_some,bne_iff_ne] at this
      exact this left
    exact param_value hq m left
  rcases w.outer_access (.inr wx) nx ax out with ⟨t,i,s,p⟩|⟨no,_⟩
  · exact p.apart ro
  exact no wx

end

/-- `Sound.settled` outside shared memory, Tensor Memory and the machine's own words. -/
theorem settled_outer {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {runs : Thread ℓ → List (StepOut Loc)}
    (hr : (ℓ.prog program).Runs runs) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted) (l : Loc)
    (out : G.space l ≠ .shared ∧ G.space l ≠ .tmem ∧ G.space l ≠ .res) : Settled G l := by
  obtain ⟨v,w⟩ := whole h hr hx ad
  have ⟨_,_,_,_,_,_,_,space,_⟩ := hx
  rw [space] at out
  exact w.outer (outer_of out)

end Lachesis.Gemm.Output
