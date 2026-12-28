import Kernels.FA4Backward.Fetch

/-! # Entry sequences

Only the first launch starts on its first parameter load. The other four
execute the dependency wait and the jump back to the original text first.
The tables below give register values at the first nonparameter instruction
in each text. Preserve the unused halves of vector loads as arbitrary values. -/

namespace Lachesis.Backward.Entry
open Front Flow Setup Fields

variable {S : Launches} {t : S.Thread} {Q T : Type} {P : Plan Place Q T}
  {q q₀ : Q} {K : State → Prop} {Ok : State → Record → Prop} {b : Regs} {n : Nat}

def start : Record := ⟨[[.asyncWait .start]],[]⟩

theorem wait (D : Setup S) (later : t.1.val ≠ 0)
    (tag : ∃ a, P.does 0 q₀ start a 0 q)
    (known : Knows (S.prog.env t).start b) (init : K {})
    (cont : Go (S.prog.env t) Ok P K n 0 0 b q) :
    Sim (S.prog.env t) Ok P (n+2) (S.prog.env t).start q₀ := by
  let e := S.prog.env t
  let s := e.start
  have first : e.code[s.pc]? = some (none,.asyncWait .start) := by
    change (S.prog.env t).code[(S.prog.env t).entry]? = _
    rw [(D.dispatch t).1,(D.dispatch t).2,ite_eq_right later,ite_eq_right later]; simp
  have second : e.code[s.adv.pc]? = some (none,.bra 0) := by
    change (S.prog.env t).code[(S.prog.env t).entry+1]? = _
    rw [(D.dispatch t).1,(D.dispatch t).2,ite_eq_right later,ite_eq_right later]; simp
  have yes : Valid e s start s.adv := by
    unfold Valid; rw [first]; exact ⟨.all,.all,rfl⟩
  have jump : Valid e s.adv ⟨[],[]⟩ { s with pc := 0 } := by
    unfold Valid; rw [second]; exact ⟨.all,.all,rfl⟩
  refine .inr (.inr ⟨⟨_,_,yes⟩,?_⟩)
  intro r z hv _
  change Valid e s r z at hv
  unfold Valid at hv; rw [first] at hv
  obtain ⟨_,_,he⟩ := hv
  change some (start,s.adv) = some (r,z) at he
  cases he
  obtain ⟨a,ha⟩ := tag
  refine .inl ⟨a,q,ha,.inr (.inr ⟨⟨_,_,jump⟩,?_⟩)⟩
  intro r z hz _
  obtain ⟨rfl,rfl⟩ := valid_bra second hz
  exact .inl ⟨P.idle,q,P.idles 0 q,cont _ ⟨rfl,rfl,known,init⟩⟩

def xyz (t : S.Thread) (x y : Nat) : Regs :=
  [(0,tid t),(1,block t % x),(2,block t / x % y),(3,block t / (x*y))]

theorem xyz_known {x y : Nat}
    (h : (S.prog.env t).start.regs = fun r =>
      [tid t, block t % x, block t / x % y, block t / (x*y)][r]?) :
    Knows (S.prog.env t).start (xyz t x y) := by
  intro r v hv
  rw [h]
  rcases r with _ | _ | _ | _ | r
  all_goals exact hv

def pair (c : Call) (t : S.Thread) : Regs :=
  let x := 2*c.pairs
  [(0,tid t),(1,block t % x),(2,block t % x / 2),
   (3,block t / x % c.packs),(4,block t / (x*c.packs)),(5,2),(6,block t % 2)]

theorem pair_known (D : Setup S) (ht : t.1.val = 1) :
    Knows (S.prog.env t).start (pair D.c t) := by
  intro r v hv
  rw [D.mainRegs t ht]
  rcases r with _ | _ | _ | _ | _ | _ | _ | r
  all_goals exact hv

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def buf (c : Call) (x : Buffer) (r : Nat) : Regs :=
  [(r+2,c.base x),(r+1,c.stride x),(r,c.plane x)]

def preRegs (c : Call) (t : S.Thread) (unused : Nat) : Regs :=
  buf c (.accum .q) 26 ++ buf c .log₂ 23 ++
  [(22,c.base .lse),(21,c.queries),(20,4*c.queries),(19,8*c.heads*c.queries)] ++
  buf c .dot 16 ++
  [(15,c.base .g),(14,128),(13,1024*c.heads),(12,512),(11,1024*c.heads*c.queries),
   (10,unused),(9,c.queries),(8,c.base .o),(7,128),(6,1024*c.heads),(5,512),
   (4,1024*c.heads*c.queries)] ++ xyz t c.tiles c.packs

theorem pre (D : Setup S) (ht : t.1.val = 0) (h : Accepts t P) (init : K {})
    (cont : ∀ u, Go (S.prog.env t) Ok P K n 24 0 (preRegs D.c t u) q) :
    Sim (S.prog.env t) Ok P (n+24) (S.prog.env t).start q := by
  have hc : checksAt preLoads (job t).d prepare.line 0 := by
    rw [D.pre t ht,D.entries.1]; exact preChecked
  have fit : 0 + preLoads.length ≤ 573 := by decide
  suffices go : Go (S.prog.env t) Ok P K (n+24) 0 0 (xyz t D.c.tiles D.c.packs) q by
    exact go _ ⟨by change (S.prog.env t).entry = _; rw [(D.dispatch t).2,ite_eq_left ht],
      rfl,xyz_known (D.preRegs t ht),init⟩
  refine fetch (D.preText t ht) h hc fit ?_
  have ho := D.inv.pre.tensors 0 .o (by simp)
  have hg := D.inv.pre.tensors 1 .g (by simp)
  have hl := D.inv.pre.lse
  have hw := D.inv.pre.outputs
  simp only [Call.scratch] at hw
  simp only [loaded,preLoads,List.foldl_cons,List.foldl_nil,Load.write,D.pre t ht,
    ho.1,ho.2.1,ho.2.2.1,ho.2.2.2.1,ho.2.2.2.2,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2,
    D.inv.pre.rows,hl.1,hl.2.1,hl.2.2.1,hl.2.2.2,hw.1.1,hw.1.2.1,hw.1.2.2,hw.2.1.1,
    hw.2.1.2.1,hw.2.1.2.2,hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2]
  exact cont ((D.A.ℓ.arg 0).field 12 4)

def mainRegs (c : Call) (t : S.Thread) : Regs :=
  buf c (.accum .k) 21 ++ buf c (.accum .v) 18 ++ buf c (.accum .q) 15 ++
  buf c .dot 12 ++ buf c .log₂ 9 ++ [(8,c.keys),(7,c.queries)] ++ pair c t

theorem main (D : Setup S) (ht : t.1.val = 1) (h : Accepts t P) (init : K {})
    (tag : ∃ a, P.does 0 q₀ start a 0 q)
    (cont : Go (S.prog.env t) Ok P K n 17 0 (mainRegs D.c t) q) :
    Sim (S.prog.env t) Ok P (n+19) (S.prog.env t).start q₀ := by
  have hc : checksAt mainLoads (job t).d backward.line 0 := by
    rw [D.main t ht,D.entries.2.1]; exact mainChecked
  refine wait (n:=n+17) D (by omega) tag (pair_known D ht) init ?_
  refine fetch (D.mainText t ht) h hc (by decide) ?_
  obtain ⟨hl,hd⟩ := D.inv.main.stats
  obtain ⟨hq,hv,hk⟩ := D.inv.main.sums
  simp only [loaded,mainLoads,List.foldl_cons,List.foldl_nil,Load.write,D.main t ht,
    D.inv.main.rows.1,D.inv.main.rows.2,hl.1,hl.2.1,hl.2.2,hd.1,hd.2.1,hd.2.2,hq.1,hq.2.1,hq.2.2,
    hv.1,hv.2.1,hv.2.2,hk.1,hk.2.1,hk.2.2]
  exact cont

theorem scale (D : Setup S) (ht : t.1.val = 1) (h : Accepts t P) {m : Nat}
    (cont : Go (S.prog.env t) Ok P K n 1698 m ((1279,0x3e0293ee)::b) q) :
    Go (S.prog.env t) Ok P K (n+1) 1697 m b q := by
  have hc : checksAt scaleLoads (job t).d backward.line 1697 := by
    rw [D.main t ht,D.entries.2.1]; exact scaleChecked
  refine fetch (D.mainText t ht) h hc (by decide) ?_
  simp only [loaded,scaleLoads,List.foldl_cons,List.foldl_nil,Load.write,D.main t ht,
    D.inv.main.exponent]
  exact cont

def out (c : Call) (x : Grad) (t : S.Thread) (u : Nat) : Regs :=
  [(9,128),(8,u),(7,if x = .q then 1024*c.heads else 128*c.heads),
   (6,c.stride (.accum x)),(5,c.plane (.accum x)),(4,c.base (.accum x))] ++
  xyz t (if x = .q then c.tiles else (c.keys+127)/128) (c.groups x)

def dqRegs (c : Call) (t : S.Thread) (u v : Nat) : Regs :=
  [(16,Call.postScale .q),(15,c.rows .q),(14,v),(13,512),
   (12,c.rows .q * c.channels .q * 128),(11,128),(10,c.base (.result .q))] ++ out c .q t u

def kvRegs (c : Call) (x : Grad) (t : S.Thread) (u v : Nat) : Regs :=
  [(15,Call.postScale x),(14,c.rows x),(13,v),(12,128),
   (11,c.rows x * c.channels x * 128),(10,c.base (.result x))] ++ out c x t u

theorem dq (D : Setup S) (ht : t.1.val = 2) (h : Accepts t P) (init : K {})
    (tag : ∃ a, P.does 0 q₀ start a 0 q)
    (cont : ∀ u v, Go (S.prog.env t) Ok P K n 11 0 (dqRegs D.c t u v) q) :
    Sim (S.prog.env t) Ok P (n+13) (S.prog.env t).start q₀ := by
  have shape : D.c.Finish (job t).ℓ .q := by rw [D.dq t ht]; exact D.inv.dq
  have pr : (job t).d = finishQ.program := by rw [D.dq t ht,D.entries.2.2.1]
  have sr := single t shape.shape.1 shape.shape.2.1 (by rw [pr]; rfl)
  have tx : OfText (S.prog.env t) finishQ.line 602 0 := D.finishText t shape pr
  have hc : checksAt dqLoads (job t).d finishQ.line 0 := by rw [pr]; exact dqChecked
  refine wait (n:=n+11) D (by omega) tag (xyz_known sr) init ?_
  refine fetch tx h hc (by decide) ?_
  obtain ⟨base,rows,span,plane,st⟩ := shape.out
  simp only [ite_true] at st
  have hs : ((job t).ℓ.arg 2).field 0 4 = Call.postScale .q := by rw [shape.scale]; rfl
  simp only [loaded,dqLoads,List.foldl_cons,List.foldl_nil,Load.write,base,plane,st.1,st.2.1,
    st.2.2,shape.sums.1,shape.sums.2.1,shape.sums.2.2,hs,show 8+4=12 by rfl,show 16+4=20 by rfl,
    rows,span]
  exact cont (((job t).ℓ.arg 1).field 16 4) (((job t).ℓ.arg 1).field 8 4)

theorem kv (D : Setup S) {x : Grad} (hx : x ≠ .q) (later : t.1.val ≠ 0)
    (shape : D.c.Finish (job t).ℓ x) (pr : (job t).d = finishKV.program)
    (h : Accepts t P) (init : K {}) (tag : ∃ a, P.does 0 q₀ start a 0 q)
    (cont : ∀ u v, Go (S.prog.env t) Ok P K n 10 0 (kvRegs D.c x t u v) q) :
    Sim (S.prog.env t) Ok P (n+12) (S.prog.env t).start q₀ := by
  have sr := single t shape.shape.1 shape.shape.2.1 (by rw [pr]; rfl)
  have tx : OfText (S.prog.env t) finishKV.line 558 0 := by
    simpa only [ite_eq_right hx] using D.finishText t shape (by rw [ite_eq_right hx,pr])
  have hc : checksAt kvLoads (job t).d finishKV.line 0 := by rw [pr]; exact kvChecked
  refine wait (n:=n+10) D later tag (xyz_known sr) init ?_
  refine fetch tx h hc (by decide) ?_
  obtain ⟨base,rows,span,plane,st⟩ := shape.out
  rw [ite_eq_right hx] at st
  have hs : ((job t).ℓ.arg 2).field 0 4 = Call.postScale x := by
    rw [shape.scale]; cases x <;> rfl
  simp only [loaded,kvLoads,List.foldl_cons,List.foldl_nil,Load.write,base,plane,st.1,st.2,
    shape.sums.1,shape.sums.2.1,shape.sums.2.2,hs,show 8+4=12 by rfl,show 16+4=20 by rfl,rows,span]
  specialize cont (((job t).ℓ.arg 1).field 16 4) (((job t).ℓ.arg 1).field 8 4)
  simp only [kvRegs,out,ite_eq_right hx] at cont
  rw [ite_eq_right hx]
  exact cont

end Lachesis.Backward.Entry
#print axioms Lachesis.Backward.Entry.pre
#print axioms Lachesis.Backward.Entry.main
#print axioms Lachesis.Backward.Entry.scale
#print axioms Lachesis.Backward.Entry.dq
#print axioms Lachesis.Backward.Entry.kv
