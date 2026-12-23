import Proofs.Snapshot.Fp8Gemm.Result.Unit

/-! # Which bytes a multiply's operands hold

The `q`-th multiply of a visit reads, in the CTA of rank `x`, the `q`-th group of 32 terms of the lines of that CTA's half
tile. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Reader Iterations Prologue Inputs Defined.Tile
open Lachesis.Gemm.Output (spot)

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} {t : Thread ℓ} {i j k q z m p : Nat}

/-- Entry `κ` of the `q`-th group of line `r` of the operand that a CTA of rank `x` on half tile `y` holds. -/
noncomputable def lineEntry (ℓ : KLaunch) (d : Matrix.Operand) (x : Nat) (y : Nat × Nat) (r q κ : Nat) : Option Loc :=
  match d with
  | .A => entry ℓ (tensor ℓ program 128) (M ℓ) (128*y.1+r) (32*q+κ)
  | .B => entry ℓ (tensor ℓ program 384) (N ℓ) (128*y.2+64*(x%2)+r) (32*q+κ)

theorem workers (F : Cells.Full v win) (u : Fin ℓ.nctas) : Workers v u win where
  load _ _ role := ⟨F.elec,role,fun y _ _ => F.present y⟩
  multiply t _ role lead := ⟨F.elec,role,F.present t,lead,fun _ lt _ => (F.real t).clean _ lt⟩

/-- **What a multiply reads of its operands**: each byte is the launch's, or the padding past the matrix's edge. -/
theorem operand_bytes (F : Cells.Full v win) {w : Mma.Worker v win t} (s : Step w i q k) (yes : won win t = true)
    {e g : E} {fp : List Loc} {y : Val} (pos : v.name e = .unit t k z p) (issue : Cells.Issue v t k z (.mma (128*(i%4)) (256,128)) g)
    (ev : G.ev e = .unit g ⟨fp,.read .weak (.feed .src) y⟩) {side : Side Loc} {d : Matrix.Operand} {x : Fin 4} (pair : x.val/2 = ℓ.clusters.rank t.1/2)
    (maps : ∀ n, side.sh n = ((Prog.env (ℓ.prog program) t).mapa n x).map (.cluster,·))
    (rows : MatrixRows (Prog.env (ℓ.prog program) t) .f8f6f4 side (Matrix.word (stageOf ℓ i q) (slice q) d) false (Matrix.rows d) fp) :
    fp.length = Matrix.rows d*32 ∧ (∀ l ∈ fp, G.space l = .shared ∧ G.home l = ℓ.clusters.cta t.1 x) ∧ ∀ r < Matrix.rows d, ∀ κ < 32,
      Supplied G e (32*r+κ) (lineEntry ℓ d x (mine ℓ (ℓ.clusters.cta t.1 x) (site v t i).1 (site v t i).2) r q κ) := by
  obtain ⟨len,at_⟩ := row_byte (u := t.1) (j := slice q) h rfl maps rows
  have homes : ∀ l ∈ fp, G.space l = .shared ∧ G.home l = ℓ.clusters.cta t.1 x := by
    intro l hl
    obtain ⟨n,lt,eq⟩ := List.getElem_of_mem hl
    have r : n/32 < Matrix.rows d := by omega
    have := at_ (n/32) (n%32) r (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod,List.getElem?_eq_getElem lt,eq] at this
    rw [Option.some.inj this]
    exact Box.sharedAt v (boxOf d (stageOf ℓ i q) x (n/32) r) t.1 (swizzled (128*(n/32%64)+(32*(slice q).val+n%32)))
  refine ⟨by omega,homes,fun r hr κ hκ => ?_⟩
  have hit := at_ r κ hr hκ
  have lead := w.lead
  have small : (slice q).val < 4 := (slice q).isLt
  have ord : turn (boxOf d (stageOf ℓ i q) x r hr).slot ((i*Iterations.count ℓ+q/4)/8) = i*Iterations.count ℓ+q/4 := by
    simp only [boxOf,turn]; omega
  have used : UseByte v t.1 win (boxOf d (stageOf ℓ i q) x r hr) ((i*Iterations.count ℓ+q/4)/8) (swizzled (128*(r%64)+(32*(slice q).val+κ))) e := by
    refine ⟨swizzled_lt (by omega),by rw [Exec.In,Exec.fp,ev]; exact List.mem_of_getElem? hit,t,w,line (slice q),k,z,p,g,_,fp,y,
      ⟨rfl,?_,yes⟩,by have := (line_marked (slice q)).2.1; omega,(line_marked (slice q)).2.2,by rw [ord]; exact s.at_,pos,issue.2,rfl,ev,homes⟩
    simp only [Inputs.lead,Box.pair,boxOf,Inputs.group]; omega
  obtain ⟨f,fill,_,rf⟩ := used.source (workers F t.1)
  have got := fed F fill ord s.small (Nat.mod_lt _ (by decide)) (by omega) (m := t) rfl w.role s.within s.live.le
  have same : boxEntry ℓ (boxOf d (stageOf ℓ i q) x r hr) (mine ℓ (ℓ.clusters.cta t.1 (boxOf d (stageOf ℓ i q) x r hr).receiver) (site v t i).1 (site v t i).2)
      (r%64) (128*(q/4)+(32*(slice q).val+κ)) = lineEntry ℓ d x (mine ℓ (ℓ.clusters.cta t.1 x) (site v t i).1 (site v t i).2) r q κ := by
    have k' : 128*(q/4)+(32*(slice q).val+κ) = 32*q+κ := by have : (slice q).val = q%4 := rfl; omega
    rw [k']
    cases d with
    | A =>
      simp only [boxEntry,lineEntry,boxOf,Matrix.Operand.piece]
      congr 1; omega
    | B => simp only [boxEntry,lineEntry,boxOf,Matrix.Operand.piece,Nat.mod_eq_of_lt (show r < 64 from hr)]
  rw [same] at got
  exact got.supplied (by rw [Exec.fp,ev]; exact hit) rf

/-- The lines that issue a multiply are the four. -/
theorem multiply_line {k dst : Nat} {dims : Nat × Nat} {guard : Option (Nat × Bool)} {o : Instr Nat}
    (site : program.body[k]? = some (guard,o)) (kind : o.emits (.mma dst dims)) : ∃ j, k = line j := by
  cases o <;> try contradiction
  case mma => obtain ⟨j,eq⟩ := Mma.position site; exact ⟨j,eq.symm⟩
  case cpBulk _ _ _ _ _ mb _ _ => cases mb <;> contradiction

/-- **What a multiply does, it does as a step of a visit**, in one CTA of its pair. -/
theorem issued_step (F : Cells.Full v win) {w u : E} {dst : Nat} {shape : Nat × Nat} (issued : G.Issued w u (.mma dst shape)) :
    ∃ t k z, ∃ W : Mma.Worker v win t, ∃ i q, Step W i q k ∧ z < 2 ∧
      Cells.Leads ℓ ⟨Cells.half ℓ t.1 z,Cells.half_lt h t.1.isLt⟩ t ∧ G.issueOf w = some u ∧ Cells.Issue v t k z (.mma (128*(i%4)) (256,128)) u := by
  obtain ⟨iw,kind⟩ := issued
  cases ev : G.ev w with
  | init | own => simp [Exec.issueOf,ev] at iw
  | unit u' y =>
  simp only [Exec.issueOf,ev,Option.some.injEq] at iw
  subst u'
  obtain ⟨t,k,z,p,out,_,stamp,row,hit,who,_⟩ := Prog.unit_name v.index.atName ev
  obtain ⟨us,index,_⟩ := Option.bind_eq_some_iff.mp hit
  have lt := (List.getElem?_eq_some_iff.mp index).1
  have live := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨guard,o,site,_⟩ := ((v.run t).step row).frame
  obtain ⟨_,next⟩ := v.index.emitted (v.run t) stamp row site
  obtain ⟨issue,_,own,emits⟩ := Instr.step_emits next (List.ne_nil_of_mem (List.mem_of_getElem? index))
  have evu := v.index.own (v := .issue issue) who row (by simp [own,lt])
  rw [Exec.asyncOp,evu] at kind
  cases Option.some.inj kind
  obtain ⟨j,pc⟩ := multiply_line site emits
  obtain ⟨yes,lo,hi⟩ := line_marked j
  have ne : out ≠ ⟨[],[]⟩ := by rintro rfl; simp at index
  obtain ⟨start,role⟩ := Iterations.route v (d := .mma) (k := k) (t := t) (by simp only [Reader.sites]; omega) (by simp only [Reader.sites]; omega) row ne
  have even := Mma.pair_leader v (t := t) (k := k) live.le (by omega) (by omega)
  have W : Mma.Worker v win t := (workers F t.1).multiply t rfl role even
  obtain ⟨i,bound,first,last⟩ := v.segment t role start live.le (by simp only [Reader.sites]; omega) (by simp only [Reader.sites]; omega)
  obtain ⟨q,_,s⟩ := stepped W ⟨bound,first,last⟩ live pc
  have two : z < 2 := by
    obtain ⟨_,_,_,_,_,_,_,_,units⟩ := Cells.multiplies v F.zero role (F.present t) even s.within row (fun j lt => F.ready t (lt.trans live)) (F.real t row)
      (factor (slice q)) s.at_.pc
    exact (units z _ index).1
  obtain ⟨_,_,g,_,_,theirs,_⟩ := s.unit F two
  obtain rfl := v.index.inj (theirs.1.trans who.symm)
  have warp : t.2.val/32 = 0 := by
    simp only [View.assigned,Gemm.job] at role
    split_ifs at role <;> simp_all
  exact ⟨t,k,z,W,i,q,s,two,⟨Cells.half_pair h rfl,even,warp⟩,by rw [Exec.issueOf,ev],theirs⟩

end Lachesis.Gemm.Result
