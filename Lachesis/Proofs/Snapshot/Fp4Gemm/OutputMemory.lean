import Proofs.Snapshot.Fp4Gemm.OutputOrders
import Proofs.Snapshot.Fp4Gemm.ValidAlloc
import Proofs.Snapshot.Fp8Gemm.Confined
import Proofs.Kit.Input

/-! # The tensors are settled

Global memory is read by the loads of `alpha` and of the boxes, at bytes of the inputs, and written by the copies of the strips, at
elements of the output, which lies apart (`heap_access`). An element's address tells the CTA and the strip, so two copies that
write one byte are of one strip, by two lanes of warp 0: both ship the same staged bytes and write one number (`same_write`). -/
namespace Lachesis.Fp4.Stage
open Front Static Project Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t t' : Thread ℓ} {V V' m n : Nat}
  {x x' y y' z g g' w e : E} {l : Loc} {ls ld ls' ld' : List Loc} {r : StepOut Loc} {σ τ : State} {b : Bool}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-! ## Who touches a tensor -/

theorem outer_heap {k o : Nat} : Outer (.heap k o) := .inl ⟨_,_,rfl⟩

/-- A unit's bytes and cells are no tensor's. -/
theorem factor_heap (h : Host ℓ) {q i k o : Nat} (hq : q < 12) (hit : Touch r (.heap k o) b) (run : Took Eₜ σ (factor (464 + 4 * q) (fillFrom (i % 5) q)) r τ) : False := by
  obtain ⟨own,_,each⟩ := h.copies_units hq run
  rcases hit with ⟨hs,ha,_,_⟩ | ⟨hu,ha,m,_⟩
  · rw [own,List.mem_singleton] at hs; subst hs; cases List.eq_of_mem_replicate ha
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨_,_,_,rfl,out,cells⟩ := each n _ hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨_,_,e⟩ := out _ m; cases e
  · obtain ⟨_,_,e,_⟩ := (cells _).mp m; cases e

set_option maxHeartbeats 1000000 in
/-- **What a call does at a tensor's byte**, but the loads of the ring and the copies of factors. Only the copy of a strip writes one, and one load reads `alpha`. -/
theorem touch_heap (h : Host ℓ) {k o i j p : Nat} {x : Nat → Nat} (hit : Touch r (.heap k o) b) (other' : p ∉ ships ++ fills)
    (run : Took Eₜ σ (call ℓ (rank t) t.2.val (pair t) i j x p) r τ) : p = 830 ∨ b = false ∧ ∃ n, Input ℓ n ∧ ℓ.allocLoc 1 n = some (.heap k o) := by
  have none' {i : Instr Nat} (run : Took Eₜ σ i r τ) (yes : confined i = true) : False := by rw [hit.confined outer_heap run] at yes; cases yes
  have param {k' a : Nat} {ds : List Nat} (run : Took Eₜ σ (.ld .weak (.sp .param) k' ds (.imm a)) r τ) : False := by
    obtain ⟨_,_,_,_,e⟩ := touched_load hit run
    obtain ⟨_,_,_,e⟩ := KLaunch.param_locate ℓ (ps := params') rfl e
    cases e
  have fetch' {a : Nat} (run : Took Eₜ σ (.prefetchMap (.imm a)) r τ) : False := by
    obtain ⟨rfl,_⟩ := Shape.prefetchMap run
    rcases hit with ⟨hs,_⟩ | ⟨hu,_⟩ <;> contradiction
  have one {d : Nat} (run : Took Eₜ σ (.ld .weak (.sp .global) 4 [d] (.imm (alpha ℓ))) r τ) : b = false ∧ ∃ n, Input ℓ n ∧ ℓ.allocLoc 1 n = some (.heap k o) := by
    have reads : b = false := by
      cases b with
      | false => rfl
      | true => exact (Touch.load_only run hit).elim
    obtain ⟨i,hi,j,hj,e⟩ := touched_load hit run
    simp only [List.length_cons,List.length_nil] at hi
    exact ⟨reads,_,⟨(alpha ℓ,4),by simp [loaded],by dsimp only; omega,by dsimp only; omega⟩,global_heap e⟩
  revert run other'
  by_lines
    intro other' run
    first
      | exact absurd (by decide) other'
      | exact (none' run rfl).elim
      | with_reducible exact .inl rfl
      | exact (param run).elim
      | with_reducible exact (fetch' run).elim
      | with_reducible exact (create_near hit run).elim
      | with_reducible exact .inr (one run)

/-- **A tensor's byte is written by the copies of the strips and otherwise only read, in an input.** -/
theorem heap_access (W : Whole T) {k o : Nat} (at_ : G.In x (.heap k o)) (mem : G.IsMemOp x) (ni : ¬G.IsInit x) :
    (∃ t V m g y ls ld, Taken T t V m g y x ls ld) ∨ ¬G.Writes x ∧ ∃ n, Input ℓ n ∧ ℓ.allocLoc 1 n = some (.heap k o) := by
  obtain ⟨t,m,⟨a,j,c,d,p⟩,r,D,_,st⟩ := place_at T mem ni at_
  by_cases line : p = 830
  · subst line
    obtain ⟨V,_,e,_⟩ := (made_out (p := ⟨a,j,c,d,830⟩) (by decide : (830 : Nat) ∈ outLines)).mp D.made
    rw [e] at D
    obtain ⟨_,_,_,_,⟨K,hl⟩ | ⟨K,_⟩⟩ := taken_at W D st
    · obtain ⟨_,_,e⟩ := K.stage _ hl; cases e
    · exact .inl ⟨_,_,_,_,_,_,_,K⟩
  right
  have byte {u q : Nat} : Loc.heap k o ≠ octet u q := by simp [octet]
  by_cases load : p ∈ ships
  · obtain ⟨N,_,e,_⟩ := (made_ring T.host (p := ⟨a,j,c,d,p⟩) (List.mem_append_left _ (List.mem_append_left _ (.tail _ load)))).mp D.made
    rw [e] at D
    obtain ⟨ls,ld,lf,n,y,w,rfl,read,span,_⟩ := D.loads load
    have far {l : Loc} (hl : l ∈ ld ++ lf) : l ≠ .heap k o := by obtain ⟨_,_,rfl⟩ := (span l).mp hl; exact byte.symm
    cases st with
    | @own i j _ _ _ hx => rcases i with _ | i <;> rcases j with _ | j <;> simp [tileRec] at hx
    | @unit i _ _ _ _ _ hb ev _ eq hl =>
      obtain ⟨_,hu,hj⟩ := Option.bind_eq_some_iff.mp hb
      rcases i with _ | i <;> simp only [tileRec,List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,reduceCtorEq] at hu
      obtain rfl := Option.some.inj hu
      have mem := List.mem_of_getElem? hj
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ite_nil_left] at mem
      rcases mem with (rfl | rfl | rfl) | ⟨_,rfl⟩
      · refine ⟨?_,read _ hl⟩
        rw [Exec.Writes,Exec.acc?,ev]; dsimp only; rw [Cells.op_read (Access.mk.inj eq).2]; simp [Op.writes]
      · exact (far (List.mem_append_left _ hl) rfl).elim
      · obtain ⟨_,_,e⟩ := mem_bytes.mp hl; exact (byte e).elim
      · exact (far (List.mem_append_right _ hl) rfl).elim
  have what {b : Bool} (hit : Touch r (.heap k o) b) := touch_heap T.host hit (fun m => by
    obtain fill := (List.mem_append.mp m).resolve_left load
    obtain ⟨_,_,_,e⟩ := made_work (p := ⟨a,j,c,d,p⟩) (List.mem_append_left _ fill) D.made
    obtain ⟨f,hf⟩ := List.mem_iff_getElem?.mp fill
    have run := D.took
    rw [e,fill_call hf] at run
    exact factor_heap T.host (List.getElem?_eq_some_iff.mp hf).1 hit run) D.took
  cases st with
  | own _ ev hx hl =>
    obtain ⟨_,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨pure,read⟩ := (what (.own (List.mem_of_getElem? hs) (List.mem_of_getElem? hj) hl rfl)).resolve_left line
    exact ⟨by rw [Exec.Writes,Exec.acc?,ev]; simpa [Warp.writes_mapR] using pure,read⟩
  | unit _ hb ev _ eq hl =>
    obtain ⟨_,hs,hj⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨pure,read⟩ := (what (.unit (List.mem_of_getElem? hs) (List.mem_of_getElem? hj) hl rfl)).resolve_left line
    refine ⟨?_,read⟩
    rw [Exec.Writes,Exec.acc?,ev]
    change ¬(Op.writes _ = true)
    rw [← Warp.writes_mapR v.name,(Access.mk.inj eq).2,Warp.writes_mapR,pure]; decide

/-! ## Two lanes write one number -/

/-- A number is its bytes. -/
theorem bytes_eq {n n' k : Nat} (hn : n < 2^(8*k)) (hn' : n' < 2^(8*k)) (all : ∀ i < k, bits n (8*i) 8 = bits n' (8*i) 8) : n = n' := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 8*k
  · have := congrArg (Nat.testBit · (b%8)) (all (b/8) (by omega))
    simp only [bits,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.mod_lt b (show 8 > 0 by decide),decide_true,Bool.true_and] at this
    rwa [show b%8 + 8*(b/8) = b by omega] at this
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn' (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- **Reads of the same data bytes from the same stores return one number.** -/
theorem reads_agree {r r' : E} (ad : G.Admitted) (rd : G.Reads r) (rd' : G.Reads r') (fp : G.fp r = G.fp r') (byte : ∀ l, G.In r l → (G.space l).bits = 8)
    (num : ∀ w l, G.rf w l r → G.rf w l r' ∧ ∃ n, G.wv w = .num n) : G.rv r = G.rv r' ∧ ∃ n, G.rv r = .num n := by
  have one {w l} (h : G.rf w l r') : G.rf w l r := by
    obtain ⟨w',h'⟩ := ad.wf.rf_total r l rd (by have := (ad.wf.rf_wf _ _ _ h).2.2.2; rwa [Exec.In,fp])
    rwa [ad.wf.rf_unique _ _ _ _ h (num _ _ h').1]
  have data {w l} (h : G.rf w l r) : (G.wv w).obj = false := by obtain ⟨_,n,e⟩ := num w l h; rw [e]; rfl
  have width {fp : List Loc} (all : ∀ l ∈ fp, (G.space l).bits = 8) : (fp.map fun l => (G.space l).bits).sum = 8 * fp.length := by
    induction fp with
    | nil => rfl
    | cons a fp ih => rw [List.map_cons,List.sum_cons,all a (.head _),ih fun l m => all l (.tail _ m),List.length_cons]; omega
  have byte' : ∀ l ∈ G.fp r, (G.space l).bits = 8 := byte
  rcases ad.wf.rv_wf r rd with ⟨o,w,l,h,e⟩ | ⟨⟨n,hn,lt⟩,parts⟩
  · rw [e,data h] at o; cases o
  rcases ad.wf.rv_wf r' rd' with ⟨o,w,l,h,e⟩ | ⟨⟨n',hn',lt'⟩,parts'⟩
  · rw [e,data (one h)] at o; cases o
  rw [width byte'] at lt
  rw [← fp,width byte'] at lt'
  refine ⟨?_,n,hn⟩
  rw [hn,hn']
  congr 1
  refine bytes_eq lt lt' fun i hi => ?_
  have hl := List.getElem?_eq_getElem hi
  have mem := List.getElem_mem hi
  generalize (G.fp r)[i] = l at hl mem
  obtain ⟨w,h⟩ := ad.wf.rf_total r l rd mem
  obtain ⟨h',k,hk⟩ := num w l h
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (ad.wf.rf_wf _ _ _ h).2.2.1
  have a := (parts w l h).2 i j (bits k (8*j) 8) hl hj (by rw [hk,byte' l mem]; rfl)
  have b := (parts' w l h').2 i j (bits k (8*j) 8) (fp ▸ hl) hj (by rw [hk,byte' l mem]; rfl)
  rw [hn,byte' l mem] at a
  rw [hn',byte' l mem] at b
  exact (Option.some.inj a).trans (Option.some.inj b).symm

/-- **The copies of one strip write one number over the same bytes.** -/
theorem same_write (W : Whole T) (A : Taken T t V m g x y ls ld) (B : Taken T t' V n g' x' y' ls' ld') (cta : t.1.val = t'.1.val) : G.SameWrite y y' := by
  have h := T.host
  obtain ⟨z,ex⟩ := A.read
  obtain ⟨z',ex'⟩ := B.read
  have ey := A.write
  have ey' := B.write
  have p := pair_of cta
  have rk : rank t = rank t' := by unfold rank; rw [cta]
  have co : corner ℓ t V = corner ℓ t' V := by unfold corner; rw [p,rk]
  obtain ⟨ps,hps,hls,hld⟩ := A.from'
  obtain ⟨ps',hps',hls',hld'⟩ := B.from'
  rw [← co,← rk] at hps'
  obtain rfl := Option.some.inj (hps.symm.trans hps')
  obtain rfl : ls = ls' := by rw [hls,hls',cta,rk]
  obtain rfl := Option.some.inj (hld.symm.trans hld')
  have rd : G.Reads x := by rw [Exec.Reads,Exec.acc?,ex]; rfl
  have rd' : G.Reads x' := by rw [Exec.Reads,Exec.acc?,ex']; rfl
  have fx : G.fp x = ls := by rw [Exec.fp,ex]
  have fx' : G.fp x' = ls := by rw [Exec.fp,ex']
  have where' {l} (hl : G.In x l) : ∃ o, l = octet t.1 o := by obtain ⟨j,_,e⟩ := A.stage l (by rwa [Exec.In,fx] at hl); exact ⟨_,e⟩
  obtain ⟨same,k,hk⟩ := reads_agree v.admitted rd rd' (fx.trans fx'.symm) (fun l hl => by obtain ⟨o,rfl⟩ := where' hl; rw [(octet_home v _ _).1]; rfl) fun w l rf => by
    obtain ⟨_,_,aw,at_⟩ := v.admitted.wf.rf_wf _ _ _ rf
    obtain ⟨o,rfl⟩ := where' at_
    obtain ⟨s,c,i,q,K,_⟩ := A.source W rf
    obtain ⟨w',rf'⟩ := v.admitted.wf.rf_total x' _ rd' (by rw [Exec.In,fx',← fx]; exact at_)
    obtain ⟨s',c',i',q',K',_⟩ := B.source W rf'
    obtain rfl := K.one h K' aw (v.admitted.wf.rf_wf _ _ _ rf').2.2.1
    obtain ⟨_,ew⟩ := K.ev
    exact ⟨rf',_,by simp [Exec.wv,Exec.acc?,ew,Op.mapR]; rfl⟩
  have wy : G.wv y = G.rv x := by simp [Exec.wv,Exec.acc?,ey]
  have wy' : G.wv y' = G.rv x' := by simp [Exec.wv,Exec.acc?,ey']
  refine ⟨⟨by rw [Exec.Writes,Exec.acc?,ey]; rfl,by rw [Exec.Reads,Exec.acc?,ey]; simp [Op.reads]⟩,⟨by rw [Exec.Writes,Exec.acc?,ey']; rfl,by rw [Exec.Reads,Exec.acc?,ey']; simp [Op.reads]⟩,
    by rw [Exec.fp,Exec.fp,ey,ey'],by rw [wy,wy',same],by rw [wy,hk]⟩

/-! ## The tensors are settled -/

/-- The output is apart from the inputs. -/
theorem not_input (h : Host ℓ) (a : Within t V n) (b : Input ℓ n) : False := by
  obtain ⟨x,y,w,hw,hx,hy,_,_,_,_,rfl⟩ := a.made
  obtain ⟨z,mem,lo,hi⟩ := b
  have apart := h.apart z mem
  unfold Apart written at apart
  unfold element at lo hi
  dsimp only at apart
  have := Nat.mul_le_mul_right (N ℓ) (show y + 1 ≤ M ℓ from hy)
  rw [Nat.succ_mul] at this
  rw [Nat.mul_assoc] at apart
  omega

/-- **Every byte of global memory is settled.** -/
theorem settled_heap (W : Whole T) (k o : Nat) : Settled G (.heap k o) := by
  have h := T.host
  have apart {t V m g y x ls ld} (C : Taken T t V m g y x ls ld) (at_ : G.In x (.heap k o)) : ∃ n, Within t V n ∧ ℓ.allocLoc 1 n = some (.heap k o) :=
    C.cells _ (by rwa [Exec.In,Exec.fp,C.write] at at_)
  have clash {t V m g y x ls ld} (C : Taken T t V m g y x ls ld) (at_ : G.In x (.heap k o)) (inp : ∃ n, Input ℓ n ∧ ℓ.allocLoc 1 n = some (.heap k o)) : False := by
    obtain ⟨n,a,e⟩ := apart C at_
    obtain ⟨n',b,e'⟩ := inp
    obtain rfl := KLaunch.allocLoc_inj e e'
    exact not_input h a b
  constructor
  · rintro ⟨x,y,wx,my,nx,ny,ax,ay,_,_,_,_,no⟩
    rcases heap_access W ax (.inr wx) nx with ⟨t,V,m,g,z,ls,ld,A⟩ | ⟨bad,_⟩
    swap; · exact bad wx
    rcases heap_access W ay my ny with ⟨t',V',m',g',z',ls',ld',B⟩ | ⟨_,inp⟩
    · obtain ⟨n,a,e⟩ := apart A ax
      obtain ⟨n',b,e'⟩ := apart B ay
      obtain rfl := KLaunch.allocLoc_inj e e'
      obtain ⟨cta,rfl⟩ := element_one h A.inside B.inside a b
      exact no (same_write W A B cta)
    · exact clash A ax inp
  · intro w r rf _ left
    obtain ⟨ww,rd,aw,ar⟩ := v.admitted.wf.rf_wf _ _ _ rf
    rcases heap_access W ar (.inl rd) (Exec.Reads.not_init rd) with ⟨_,_,_,_,_,_,_,C⟩ | ⟨_,inp⟩
    · rw [Exec.Reads,Exec.acc?,C.write] at rd; simp [Op.reads] at rd
    by_cases iw : G.IsInit w
    · obtain ⟨n,⟨x,mem,lo,hi⟩,e⟩ := inp
      have held := h.held x mem (n - x.1) (by omega)
      rw [show x.1 + (n - x.1) = n by omega,e] at held
      have := (Valid.init_value v iw aw).2
      rw [left] at this
      simp only [Option.any_some,bne_iff_ne] at held
      exact held this.symm
    · rcases heap_access W aw (.inr ww) iw with ⟨_,_,_,_,_,_,_,C⟩ | ⟨bad,_⟩
      · exact clash C aw inp
      · exact bad ww

end Lachesis.Fp4.Stage
