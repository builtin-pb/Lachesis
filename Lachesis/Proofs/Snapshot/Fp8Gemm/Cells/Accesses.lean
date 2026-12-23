import Proofs.Snapshot.Fp8Gemm.Cells.Gates
import Proofs.Snapshot.Fp8Gemm.Cells.Elected
import Proofs.Snapshot.Fp8Gemm.Grant.Free
import Proofs.Snapshot.Fp8Gemm.Source
import Proofs.Snapshot.Fp8Gemm.Defined.Multiply
import Proofs.Snapshot.Fp8Gemm.Iterations.Product

/-! # Every access of a Tensor Memory cell

A cell is granted once, multiplied into and loaded in the visits that use its accumulator, and freed once. -/
namespace Lachesis.Gemm.Cells
open Front Project Flow Reader Warp Prologue Grant

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- `g` issued unit `q` of record `k`. -/
def Issue (v : View h runs G) (t : Thread ℓ) (k q : Nat) (o : AsyncOp) (g : E) : Prop :=
  v.name g = .own t k 0 q ∧ G.ev g = .own t (t,k) 0 (.issue o)

/-- The accesses of cell `(u,row,col)`, by turn: the grant, visit `i`'s multiplies and loads, the free. -/
inductive Acc (v : View h runs G) (win : Nat → Nat → Fin 32) (u : Fin ℓ.nctas) (row col : Nat) : WithTop Nat → E → Prop
  | grant {t : Thread ℓ} {k : Nat} {e : E} {y : Val} (pair : Paired ℓ u t.1) (lead : ℓ.clusters.rank t.1 % 2 = 0) (zero : t.2.val = 0)
      (live : k < (runs t).length) (line : ((v.run t).st k).pc = 813) (name : v.name e = .own t k 4 0)
      (ev : G.ev e = .own t (t,k) 4 (.acc ⟨cells t.1 ++ cells (mate ℓ t.1),.rmw .weak (.alloc 0 16) none y⟩)) : Acc v win u row col 0 e
  | mul {t : Thread ℓ} {p i k q : Nat} {e g : E} {y : Access Loc E .unit} (lead : Leads ℓ u t) (won : won win t = true)
      (at_ : Event v t p i k) (site : p ∈ Defined.Mma.factors.map (·.1)) (two : q < 2) (here : half ℓ t.1 q = u) (turn : i % 4 = col / 128)
      (issue : Issue v t k q (.mma (128*(i%4)) (256,128)) g) (ev : G.ev e = .unit g y) (fp : y.fp = slot u (i%4))
      (kind : (∃ w : Nat, y.op = .write .weak w) ∨ (∃ x, y.op = .read .weak (.feed .acc) x) ∧
        ∀ f ∈ Defined.Mma.factors, f.1 = p → ((v.run t).st k).regs f.2.2.2.2.2 ≠ some 0) : Acc v win u row col ((2*i+1 : Nat) : WithTop Nat) e
  | load {t : Thread ℓ} {p i k : Nat} {e g : E} {y : Val} (cta : t.1 = u) (four : 4 ≤ t.2.val/32) (at_ : Event v t p i k)
      (site : p ∈ Defined.Output.strips.map (·.1)) (low : row < 128) (turn : i % 4 = col / 128) (issue : Issue v t k 0 .tcLd g)
      (ev : G.ev e = .unit g ⟨[.cell u row col],.read .weak (.feed .tmem) y⟩) : Acc v win u row col ((2*i+2 : Nat) : WithTop Nat) e
  | free {t : Thread ℓ} {k : Nat} {e : E} {y : Val} (cta : t.1 = u) (zero : t.2.val = 0) (live : k < (runs t).length)
      (line : ((v.run t).st k).pc = 1080) (name : v.name e = .own t k 2 1)
      (ev : G.ev e = .own t (t,k) 2 (.acc ⟨cells u,.rmw .weak (.dealloc 0 16) none y⟩)) : Acc v win u row col ⊤ e

variable {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Full v win)

theorem Full.ready (F : Full v win) (t : Thread ℓ) {j : Nat} (lt : j < (runs t).length) : Ready (Prog.env (ℓ.prog program) t) ((v.run t).st j) :=
  ⟨_,_,F.real t (List.getElem?_eq_getElem lt)⟩

/-- The CTA of a pair that a cell of a grant lies in. -/
theorem in_pair (h : Host ℓ program a b c) {u : Fin ℓ.nctas} {t : Thread ℓ} {row col : Nat} (mem : Loc.cell u row col ∈ cells t.1 ++ cells (mate ℓ t.1)) :
    Paired ℓ u t.1 := by
  rcases List.mem_append.mp mem with m|m
  · exact .inl (Fin.ext (cell_rectangle.mp m).1.symm)
  right
  rw [(cell_rectangle.mp m).1]
  exact (mate_spec h t.1.isLt).2.2.1.symm

theorem in_slot {u u' m row col : Nat} : Loc.cell u row col ∈ slot u' m ↔ u = u' ∧ row < 128 ∧ col / 128 = m := by
  rw [slot,cell_rectangle]
  omega

/-- The leader's half of its pair is itself, the other its mate. -/
theorem half_pair (h : Host ℓ program a b c) {u : Fin ℓ.nctas} {t : Thread ℓ} {q : Nat} (here : half ℓ t.1 q = u) : Paired ℓ u t.1 := by
  unfold half at here
  split at here
  · exact .inl (Fin.ext here)
  right
  rw [← here]
  exact (mate_spec h t.1.isLt).2.2.1.symm

theorem half_lt (h : Host ℓ program a b c) {u q : Nat} (hu : u < ℓ.nctas) : half ℓ u q < ℓ.nctas := by
  unfold half
  split
  · exact hu
  exact (mate_spec h hu).1

theorem Unmoved.no {t : Thread ℓ} {s : State} {x : Nat} {i : Offers} {u row col : Nat} {w : Bool}
    (hit : Touch ⟨[[meetEv (Prog.env (ℓ.prog program) t) s x i]],[]⟩ (.cell u row col) w) : False := by
  cases hit with
  | own hs ha => simp only [List.mem_singleton] at hs; subst hs; simp [meetEv] at ha
  | unit hu => cases hu

include F in
theorem Full.worker {t : Thread ℓ} (role : View.assigned t .mma) (lead : ℓ.clusters.rank t.1 % 2 = 0) : Iterations.Mma.Worker v win t :=
  ⟨F.elec,role,F.present t,lead,fun _ lt _ => (F.real t (List.getElem?_eq_getElem lt)).fault⟩

set_option maxRecDepth 16000 in
include F in
/-- **Every access of a cell has its turn.** -/
theorem cover {home row col : Nat} {e : E} (at_ : G.In e (.cell home row col)) (mem : G.IsMemOp e) (init : ¬G.IsInit e) :
    ∃ u : Fin ℓ.nctas, u.val = home ∧ ∃ n, Acc v win u row col n e := by
  obtain ⟨t,k,r,row',st⟩ := v.index.standing at_ mem init
  obtain ⟨w,hit⟩ := st.touch
  obtain ⟨o,site,which,run⟩ := located v (l := .cell home row col) rfl row' hit
  have live := (List.getElem?_eq_some_iff.mp row').1
  have real := F.real t row'
  have ne : r ≠ ⟨[],[]⟩ := by rintro rfl; cases hit <;> contradiction
  cases which with
  | grant pc =>
    obtain ⟨sg,x,zero,name,ev,hm,stage,_⟩ :=
      allocated v (fun t k _ _ _ _ at_ => F.total _ (by simp [Prog.evAt,at_])) row' pc st.record at_ (by simp)
    cases stage with
    | take even is =>
      obtain rfl := List.mem_singleton.mp is
      obtain ⟨u,rfl⟩ : ∃ u : Fin ℓ.nctas, u.val = home := by
        rcases List.mem_append.mp hm with m|m
        · exact ⟨t.1,(cell_rectangle.mp m).1.symm⟩
        exact ⟨⟨_,(mate_spec h t.1.isLt).1⟩,(cell_rectangle.mp m).1.symm⟩
      exact ⟨u,rfl,_,.grant (in_pair h hm) even zero live pc name ev⟩
    | own _ is | peer _ is | look _ is | give _ is | save _ is | ask _ is | keep _ is | free _ is =>
      obtain rfl := List.mem_singleton.mp is; simp [Ev.fp,Gemm.bytes,Project.Dynamic.bytes] at hm
  | yield pc =>
    exfalso
    rcases Grant.quits h run with ⟨⟨_,rfl⟩,_⟩|⟨mt,x,blk,w,rfl,_⟩
    · exact Unmoved.no hit
    cases st with
    | unit _ hq => simp at hq
    | @own st j x name ev hx hm =>
      unfold closing Grant.quit at hx
      by_cases lead : t.2.val % 32 = 0 <;> cases blk <;> rcases st with _|_|_|_|st <;> rcases j with _|_|j <;>
        simp [syncEvs,meetEv,lead] at hx <;> subst hx <;> simp [Warp.env_meet] at hm
  | free pc =>
    have addr : ((v.run t).st k).val (Prog.env (ℓ.prog program) t) (.reg 683) = some 0 := (F.zero t k live.le).1 (by omega) (by omega)
    have cols : ((v.run t).st k).val (Prog.env (ℓ.prog program) t) (.reg 904) = some 512 :=
      (v.run t).calculate (xs := [512]) (v.start t) rfl live.le Defined.Mma.kept Defined.Mma.size (by omega) pc.le (fun _ _ _ => rfl)
    have zero := mma_warp v (by omega) (by omega) row' ne
    rcases Grant.freed h addr cols run with ⟨⟨_,rfl⟩,_⟩|⟨mt,x,y,blk,w,rfl,_⟩
    · exact (Unmoved.no hit).elim
    cases st with
    | unit _ hq => simp at hq
    | @own st j x' name ev hx hm =>
      unfold closing Grant.free at hx
      by_cases lead : t.2.val % 32 = 0
      · have eq : st = 2 ∧ j = 1 ∧ x' = ⟨cells t.1,.rmw .weak (.dealloc 0 16) none y⟩ := by
          cases blk <;> rcases st with _|_|_|_|st <;> rcases j with _|_|j <;>
            simp [syncEvs,meetEv,lead] at hx <;> subst hx <;> simp_all [Warp.env_meet]
        obtain ⟨rfl,rfl,rfl⟩ := eq
        obtain rfl := (cell_rectangle.mp hm).1
        exact ⟨t.1,rfl,_,.free rfl (by omega) live pc name ev⟩
      exfalso
      cases blk <;> rcases st with _|_|_|st <;> rcases j with _|_|j <;>
        simp [syncEvs,meetEv,lead] at hx <;> subst hx <;> simp [Warp.env_meet] at hm
  | @multiply x y z f ms pc =>
    have range : 928 ≤ ((v.run t).st k).pc ∧ ((v.run t).st k).pc ≤ 985 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at pc; omega
    obtain ⟨pos,role⟩ := Iterations.route v (d := .mma) (by change 853 ≤ _; omega) (by change _ ≤ 1024; omega) row' ne
    have warp := mma_warp v (by omega) (by omega) row' ne
    have lead := Iterations.Mma.pair_leader v (t := t) live.le (by omega) (by omega)
    obtain ⟨i,vis⟩ := v.within role pos live.le (by change 853 ≤ _; omega) (by change _ ≤ 1024; omega)
    obtain ⟨j,hj⟩ : ∃ j, (Iterations.Mma.product j).pc = ((v.run t).st k).pc := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at pc
      rcases pc with e|e|e|e <;> rw [e]
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      exact ⟨3,rfl⟩
    obtain ⟨n,hit'⟩ := (F.worker role lead).visit pos live.le hj.symm ⟨by rw [hj]; omega,by rw [hj]; omega⟩
    have elected := hit'.words.1
    obtain ⟨⟨p,a₁,b₁,f₁,z₁,e₁⟩,hf,hp⟩ : ∃ f ∈ Defined.Mma.factors, f.1 = ((v.run t).st k).pc := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at pc
      rcases pc with e|e|e|e <;> rw [e] <;> decide
    obtain ⟨_,_,w',ss,⟨flag,_⟩,sides,own,_,units⟩ := multiplies v F.zero role (F.present t) lead vis row' (fun j lt => F.ready t (lt.trans live)) real hf hp.symm
    cases st with
    | own _ _ at' =>
      rw [own] at at'
      obtain ⟨S,hS,hj'⟩ := Option.bind_eq_some_iff.mp at'
      obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hS)
      obtain ⟨_,_,eq⟩ := List.mem_map.mp (List.mem_of_getElem? hj')
      cases eq
    | @unit q j' x' g y' name at' ev iss eq hm =>
      obtain ⟨us,hus,hx⟩ := Option.bind_eq_some_iff.mp at'
      obtain ⟨two,act⟩ := units q us hus
      obtain ⟨rs,w'',rfl,others⟩ := Cells.unit h (Nat.mod_lt _ (by decide)) sides act
      obtain ⟨fp,op⟩ := Access.mk.inj eq
      have issue : Issue v t k q (.mma (128*(i%4)) (256,128)) g := ⟨iss,v.index.own iss row' (by
        rw [own]
        simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map,hus,Option.map_some])⟩
      have site' : p ∈ Defined.Mma.factors.map (·.1) := List.mem_map.mpr ⟨_,hf,rfl⟩
      have there : Event v t p i k := ⟨vis,live,hp.symm⟩
      rcases List.mem_append.mp (List.mem_of_getElem? hx) with inR|last
      · obtain ⟨_,cell⟩ := others _ inR
        obtain ⟨on,z,rfl⟩ := cell ⟨_,hm,rfl⟩
        obtain ⟨here,_,turn⟩ := in_slot.mp hm
        obtain ⟨u,rfl⟩ : ∃ u : Fin ℓ.nctas, u.val = home := ⟨⟨_,half_lt h t.1.isLt⟩,here.symm⟩
        rw [← here] at fp
        have op' : y'.op = .read .weak (.feed .acc) z := by
          revert op; cases y'.op <;> simp [Op.mapR]
        refine ⟨u,rfl,_,.mul ⟨half_pair h here.symm,lead,warp⟩ elected there site' two here.symm turn.symm issue ev fp (.inr ⟨⟨z,op'⟩,?_⟩)⟩
        intro f' hf' eq'
        have one : f' = (p,a₁,b₁,f₁,z₁,e₁) := by
          have := (by decide : ∀ x ∈ Defined.Mma.factors, ∀ y ∈ Defined.Mma.factors, x.1 = y.1 → x = y)
          exact this _ hf' _ hf eq'
        rw [one,flag]
        simpa using on
      obtain rfl := List.mem_singleton.mp last
      obtain ⟨here,_,turn⟩ := in_slot.mp hm
      obtain ⟨u,rfl⟩ : ∃ u : Fin ℓ.nctas, u.val = home := ⟨⟨_,half_lt h t.1.isLt⟩,here.symm⟩
      rw [← here] at fp
      have op' : y'.op = .write .weak w'' := by
        revert op; cases y'.op <;> simp [Op.mapR]
      exact ⟨u,rfl,_,.mul ⟨half_pair h here.symm,lead,warp⟩ elected there site' two here.symm turn.symm issue ev fp (.inl ⟨w'',op'⟩)⟩
  | @load ds x pc len =>
    have range : 1403 ≤ ((v.run t).st k).pc ∧ ((v.run t).st k).pc ≤ 1735 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at pc; omega
    obtain ⟨pos,role⟩ := Iterations.route v (d := .output) (by change 1130 ≤ _; omega) (by change _ ≤ 1852; omega) row' ne
    have four : 4 ≤ t.2.val/32 := by
      unfold View.assigned job at role
      split_ifs at role <;> first | assumption | omega | cases role
    obtain ⟨i,vis⟩ := v.within role pos live.le (by change 1130 ≤ _; omega) (by change _ ≤ 1852; omega)
    obtain ⟨b,hb,hp⟩ : ∃ b ∈ Defined.Output.strips, b.1 = ((v.run t).st k).pc := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at pc
      rcases pc with e|e|e|e <;> rw [e] <;> decide
    obtain ⟨own,flat,vs,size,unit⟩ := loads v F.zero F.total role vis row' hb hp.symm real
    have strip : b.2.2 < 4 := (by decide : ∀ b ∈ Defined.Output.strips, b.2.2 < 4) b hb
    cases st with
    | @own st j _ _ _ at' hm =>
      rw [flat _ _ _ at'] at hm
      simp [Warp.env_meet] at hm
    | @unit q j' x' g y' name at' ev iss eq hm =>
      obtain ⟨us,hus,hx⟩ := Option.bind_eq_some_iff.mp at'
      rw [unit] at hus
      obtain ⟨rfl,rfl⟩ : q = 0 ∧ us = _ := by
        cases q with
        | zero => exact ⟨rfl,(Option.some.inj hus).symm⟩
        | succ q => simp at hus
      obtain ⟨⟨l,y⟩,inZ,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hx)
      obtain rfl := List.mem_singleton.mp hm
      obtain ⟨n,hn,cell⟩ := List.mem_map.mp (List.of_mem_zip inZ).1
      obtain ⟨here,rfl,rfl⟩ := Loc.cell.inj cell
      have small := List.mem_range.mp hn
      obtain ⟨fp,op⟩ := Access.mk.inj eq
      have y'' : y' = ⟨[.cell home (t.2.val%128) (128*(i%4)+32*b.2.2+n)],.read .weak (.feed .tmem) y⟩ := by
        obtain ⟨fp',op'⟩ := y'
        dsimp only at fp op
        subst fp
        congr 1
        revert op; cases op' <;> simp [Op.mapR]
      subst y''
      subst here
      exact ⟨t.1,rfl,_,.load rfl four ⟨vis,live,hp.symm⟩ (List.mem_map.mpr ⟨_,hb,rfl⟩) (Nat.mod_lt _ (by decide)) (by omega)
        ⟨iss,v.index.own iss row' (by rw [own]; rfl)⟩ ev⟩

end Lachesis.Gemm.Cells
