import Proofs.Snapshot.Fp8Gemm.Result.Swizzle
import Proofs.Snapshot.Fp8Gemm.Result.Loader
import Proofs.Snapshot.Fp8Gemm.Result.Shared
import Proofs.Snapshot.Fp8Gemm.Result.Loaded
import Proofs.Snapshot.Fp8Gemm.Inputs.Read

/-! # What the input stages hold

`fed` is all the rest needs of the loader: a byte of a stage, written for iteration `κ` of a visit, is a byte of the
operand's lines and of the 128 terms of that iteration, copied from the launch's, or a zero past the operand's edge. It
speaks of the box filled, not of who fills it. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Traffic Inputs Iterations Defined.Tile
open Lachesis.Gemm.Output (ReadOnly spot)

/-- Write `w` puts in byte `l` the launch's byte `g`, through any number of copies, or, where `g` is none, a tile load's zero. -/
def Carries {I : Ids} [I.One] {E : Type} (X : Exec I E) (w : E) (l : I.Loc) : Option I.Loc → Prop
  | some g => ∃ s, X.IsInit s ∧ X.In s g ∧ Relation.ReflTransGen (Copies X) (s,g) (w,l)
  | none => ∃ i fp, X.asyncOp i = some .bulkMb ∧ X.ev w = .unit i ⟨fp,.write .weak 0⟩

theorem Carries.supplied {I : Ids} [I.One] {E : Type} {X : Exec I E} {w r : E} {l : I.Loc} {g : Option I.Loc} {n : Nat} (c : Carries X w l g)
    (at_ : (X.fp r)[n]? = some l) (rf : X.rf w l r) : Supplied X r n g := by
  refine ⟨w,l,at_,rf,?_⟩
  cases g <;> exact c

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Cells.Full v win)

include F in
/-- A read of a byte the kernel only reads returns the launch's. -/
theorem from_launch {e : E} {l : Loc} (rd : G.Reads e) (at_ : G.In e l) (ro : ReadOnly ℓ c l) (out : Outer l) :
    ∃ s, G.IsInit s ∧ G.In s l ∧ G.rf s l e := by
  have wf := v.admitted.wf
  obtain ⟨s,rf⟩ := wf.rf_total _ _ rd at_
  obtain ⟨ws,_,as,_⟩ := wf.rf_wf _ _ _ rf
  refine ⟨s,?_,as,rf⟩
  by_contra real
  rcases (Full.out F).outer_access (.inr ws) real as out with ⟨t,i,z,sent⟩|⟨no,_⟩
  · exact sent.apart ro
  exact no ws

/-- The entry of an operand that box `D` holds at row `r`, for `K`'s place `k`, when its CTA works on half tile `z`. -/
noncomputable def boxEntry (ℓ : KLaunch) (D : Box) (z : Nat × Nat) (r k : Nat) : Option Loc :=
  match D.input with
  | .A i => entry ℓ (tensor ℓ program 128) (M ℓ) (128*z.1+64*i.val+r) k
  | .B => entry ℓ (tensor ℓ program 384) (N ℓ) (128*z.2+64*(D.receiver.val%2)+r) k

theorem tensors (h : Host ℓ program a b c) : tensor ℓ program 128 = a ∧ tensor ℓ program 384 = b := by
  unfold tensor
  rw [h.maps.2.1,h.maps.2.2.2.1]
  exact ⟨rfl,rfl⟩

/-- A box's sender is of the other parity than its receiver, and sends `B` within its pair. -/
theorem crossed (D : Box) : D.receiver.val%2 = 1-D.rank.val%2 ∧ (D.input = .B → D.rank.val/2 = D.receiver.val/2) := by
  obtain ⟨r,s,d⟩ := D
  rcases d with i|_
  · refine ⟨?_,nofun⟩
    simp only [Box.rank,Box.pair,Box.side,Inputs.source,Inputs.lead,Inputs.group,Fin.ext_iff]
    split <;> simp only [Fin.val_one] at * <;> omega
  simp only [Box.rank,Box.pair,Box.side,Inputs.source,Inputs.lead,Inputs.group,Fin.ext_iff]
  split <;> simp only [Fin.val_one] at * <;> omega

/-- The copy that fills a box, by its record in the loader's run. -/
theorem filler {u : Fin ℓ.nctas} {D : Box} {n o : Nat} {y : E} (fill : Fill v u win D n o y) :
    ∃ (t : Thread ℓ) (k : Nat) (cs : List (Src Nat)) (w : Load.Worker v win t), Sender u win D.rank t ∧
      w.At (fun p => p.copy (ℓ.clusters.rank t.1) D.input) (turn D.slot n) k ∧ k < (runs t).length ∧ Inputs.operands v t k cs ∧
      FromTile G ((ℓ.prog program).env t) (D.input.tensor ℓ a b)
        (cs.map fun c => toInt 32 (((v.run t).st k).num ((ℓ.prog program).env t) c)) (base (mate D.rank) D.start) o (D.atByte ℓ u o) y := by
  obtain ⟨e,pay,part⟩ := fill.marked
  obtain ⟨y',fill',t',k',cs,site,record,source⟩ := landed pay fill.inside
  obtain rfl := fill.unique fill'
  cases pay.2 with
  | @copy t k _ _ _ _ w src hit pos =>
    have same : (v.name y).record = some (t,k) := by
      rcases part.atUnit (m := 0) pos with q|q <;> rw [q] <;> rfl
    cases same.symm.trans record
    exact ⟨_,_,cs,w,src,hit,v.index.record record,site,source⟩

include F in
/-- **What a byte of an input stage holds.** -/
theorem fed {u : Fin ℓ.nctas} {D : Box} {n i κ r k : Nat} {x : E} (fill : Fill v u win D n (swizzled (128*r+k)) x)
    (ord : turn D.slot n = i*Iterations.count ℓ+κ) (small : κ < Iterations.count ℓ) (hr : r < 64) (hk : k < 128)
    {m : Thread ℓ} {d : Reader.Client} {j : Nat} (here : InCluster ℓ u m) (role : View.assigned m d) (at_ : v.Within m i j) (live : j ≤ (runs m).length) :
    Carries G x (D.atByte ℓ u (swizzled (128*r+k)))
      (boxEntry ℓ D (mine ℓ (ℓ.clusters.cta u D.receiver) (site v m i).1 (site v m i).2) r (128*κ+k)) := by
  obtain ⟨t,kt,cs,w,src,hit,lt,ops,ps,g,box,mem,data⟩ := filler fill
  rw [ord] at hit
  obtain ⟨inside,coords⟩ := lines_copied F w src.sends hit small lt ops
  have even' := (sited (o := false) v F.total F.sch w.role inside.bound (inside.lo.trans lt.le)).1
  rw [(Full.out F).same_site (src.cluster.trans here.symm) w.role role inside lt.le at_ live] at even'
  rw [coords,(Full.out F).same_site (src.cluster.trans here.symm) w.role role inside lt.le at_ live,src.atRank] at box
  have rk : ℓ.clusters.rank (ℓ.clusters.cta u D.receiver) = D.receiver := (h.member u.isLt D.receiver.isLt).2.1
  have even : (base (mate D.rank) D.start) % 1024 = 0 := by
    unfold base PTX.ctaSharedWindow Box.start; cases D.input <;> simp only [Input.offset] <;> omega
  generalize site v m i = z at *
  obtain ⟨e₁,e₂⟩ := even'
  -- the entry the tile map gives
  have which : (g = none → boxEntry ℓ D (mine ℓ (ℓ.clusters.cta u D.receiver) z.1 z.2) r (128*κ+k) = none) ∧
      ∀ q, g = some q → boxEntry ℓ D (mine ℓ (ℓ.clusters.cta u D.receiver) z.1 z.2) r (128*κ+k) = ℓ.allocLoc 1 q ∧ Output.Input ℓ c q := by
    have ins := h.inputs
    have outs := h.output
    have fits {rows line : Nat} (lr : line+r < rows) (lk : 128*κ+k < K ℓ) : K ℓ*(line+r)+(128*κ+k) < rows*K ℓ := by
      have := Nat.mul_le_mul_left (K ℓ) (show line+r+1 ≤ rows from lr)
      rw [Nat.mul_succ,Nat.mul_comm _ rows] at this
      omega
    obtain ⟨ta,tb⟩ := tensors h
    obtain ⟨parity,within⟩ := crossed D
    unfold boxEntry entry
    cases input : D.input with
    | A half =>
      rw [input] at box
      have line : lineOf D.rank (mine ℓ t.1 z.1 z.2) (.A half) = 128*(mine ℓ (ℓ.clusters.cta u D.receiver) z.1 z.2).1+64*half.val := by
        unfold lineOf mine Output.tile
        rw [spot_rank h t.1,spot_rank h (ℓ.clusters.cta u D.receiver),rk,src.atRank]
        cases Defined.Tile.swaps ℓ <;> simp only [Bool.false_eq_true,ite_true,ite_false,parity] <;> omega
      rw [line] at box
      have byte := tile_byte (k := 128*κ) box even hr hk mem
      simp only [ta]
      by_cases ok : 128*(mine ℓ (ℓ.clusters.cta u D.receiver) z.1 z.2).1+64*half.val+r < M ℓ ∧ 128*κ+k < K ℓ
      · rw [ite_eq_left ok] at byte ⊢
        subst byte
        refine ⟨nofun,fun q e => ?_⟩
        cases e
        have lt := fits ok.1 ok.2
        refine ⟨rfl,?_,?_⟩
        · have := ins.2.2.1 _ lt; rwa [← Nat.add_assoc] at this
        have := outs.2.2.1; omega
      rw [ite_eq_right ok] at byte ⊢
      subst byte
      exact ⟨fun _ => rfl,nofun⟩
    | B =>
      rw [input] at box
      have line : lineOf D.rank (mine ℓ t.1 z.1 z.2) .B = 128*(mine ℓ (ℓ.clusters.cta u D.receiver) z.1 z.2).2+64*(D.receiver.val%2) := by
        unfold lineOf mine Output.tile
        rw [spot_rank h t.1,spot_rank h (ℓ.clusters.cta u D.receiver),rk,src.atRank]
        have := within input
        cases Defined.Tile.swaps ℓ <;> simp only [Bool.false_eq_true,ite_true,ite_false,parity] <;> omega
      rw [line] at box
      have byte := tile_byte (k := 128*κ) box even hr hk mem
      simp only [tb]
      by_cases ok : 128*(mine ℓ (ℓ.clusters.cta u D.receiver) z.1 z.2).2+64*(D.receiver.val%2)+r < N ℓ ∧ 128*κ+k < K ℓ
      · rw [ite_eq_left ok] at byte ⊢
        subst byte
        refine ⟨nofun,fun q e => ?_⟩
        cases e
        have lt := fits ok.1 ok.2
        rw [Nat.mul_comm (N ℓ)] at lt
        refine ⟨rfl,?_,?_⟩
        · have := ins.2.2.2.1 _ lt; rwa [← Nat.add_assoc] at this
        have := outs.2.2.2.1
        have : N ℓ*K ℓ = K ℓ*N ℓ := Nat.mul_comm _ _
        omega
      rw [ite_eq_right ok] at byte ⊢
      subst byte
      exact ⟨fun _ => rfl,nofun⟩
  obtain ⟨no,yes⟩ := which
  cases g with
  | none =>
    obtain ⟨f,lf,ev,_⟩ := data
    rw [no rfl]
    obtain ⟨_,pay,part⟩ := fill.marked
    obtain ⟨_,_,_,_,_,_,row,actual,pos,flight,box⟩ := contents pay
    obtain ⟨f',_,_,issue,act,_⟩ := v.index.unitPayload row actual flight pos box part
    obtain rfl : f = f' := by rcases act with ⟨_,e⟩|e <;> cases ev.symm.trans e; rfl
    exact ⟨f,lf,by rw [Exec.asyncOp,issue],ev⟩
  | some q =>
    obtain ⟨f,read,ls,ld,y,p,g,ev,rd,atD,atS,loc⟩ := data
    replace loc := KDecoded.global_alloc (ps := Output.params) rfl Output.held_param loc
    obtain ⟨eq,input⟩ := yes q rfl
    rw [eq,loc]
    have heap : Outer g := by obtain ⟨_,_,_,_,_,e⟩ := allocLoc_byte loc; exact .inl ⟨_,_,e⟩
    have fp : G.fp read = ls := by rw [Exec.fp,rd]
    obtain ⟨s,is,as,rf⟩ := from_launch F (e := read) (l := g) (by rw [Exec.Reads,Exec.acc?,rd]; rfl)
      (by rw [Exec.In,fp]; exact List.mem_of_getElem? atS) (.inl ⟨q,loc,input⟩) heap
    refine ⟨s,is,as,.single ⟨read,p,rf,?_,by rw [fp]; exact atS,?_,.inl ⟨f,ld,ev⟩⟩⟩
    · simp [Exec.Writes,Exec.acc?,ev,Op.writes]
    rw [Exec.fp,ev]; exact atD

end Lachesis.Gemm.Result
