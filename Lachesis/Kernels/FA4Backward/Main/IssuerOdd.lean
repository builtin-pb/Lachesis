import Kernels.FA4Backward.Main.Amount

/-! # Reporting fills from the odd CTA

The odd issuer listens locally and votes on the even full words.
Kᵀ and the nonfinal Qᵀ only count here. The next Q vote (for
a single tile, the final Qᵀ vote) also publishes those operands.
The counter is the same number of further products as on rank zero.
-/

namespace Lachesis.Backward.Main.Issuer.Odd
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i n m k : Nat}
  {f : List Act} {done : List Record → Prop} {log : List Record}

set_option maxRecDepth 24576
set_option maxHeartbeats 2400000

def vote (t : S.Thread) (p : Nat) : Act :=
  .signal (sharedBytes (block t - block t%2) p 8) .cluster .relaxed 0

def report (D : Setup S) (t : S.Thread) (pc p i : Nat) (release : Bool) : List Act :=
  .poll (sharedBytes (block t) p 8) .cta (Phase.odd .parity (i%2)) ::
    picked D t (pc+1) ((if release then [fixed residentRelease] else []) ++ [vote t p])

def start (D : Setup S) (t : S.Thread) :=
  report D t 1547 0 0 true ++ report D t 1553 16 0 true ++ report D t 1559 320 0 false

def step (D : Setup S) (t : S.Thread) (i : Nat) :=
  report D t 1568 304 i false ++ report D t 1574 0 (i+1) true ++ report D t 1580 16 (i+1) true

def endTile (D : Setup S) (t : S.Thread) (i : Nat) := report D t 1589 304 i true

def rounds (D : Setup S) (t : S.Thread) (i k : Nat) := (List.range' i k).flatMap (step D t)

def program (D : Setup S) (t : S.Thread) :=
  start D t ++ rounds D t 0 (more D t) ++ endTile D t (more D t)

def cost (D : Setup S) (t : S.Thread) := 6 + 21*more D t + 52

def regs (D : Setup S) (t : S.Thread) : Regs :=
  [(1165,more D t),(1142,1024+320),(1141,1024+304),(1140,1024+16),
    (1139,1024)] ++ held D t

def cursor (D : Setup S) (t : S.Thread) (i : Nat) : Regs :=
  (1173,i)::(1172,i%2)::regs D t

theorem setup (h : Active D t) : Span t 1516 1547 2 2 (held D t) (regs D t) 0 [] := by
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=0) (by decide)) ?_
  refine h.map_zero (p:=0) rfl rfl rfl (by decide) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=16) (by decide)) ?_
  refine h.map_zero (p:=16) rfl rfl rfl (by decide) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=304) (by decide)) ?_
  refine h.map_zero (p:=304) rfl rfl rfl (by decide) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=320) (by decide)) ?_
  refine h.map_zero (p:=320) rfl rfl rfl (by decide) ?_
  have hp : pairX D t < D.c.pairs := (D.main_bounds t h.launch).2.1
  have hc := D.inv.sizes
  have tx := h.text
  let x850 := AluOp.apply (.shr 32 true) [D.c.queries,31]
  let x851 := AluOp.apply (.shr 32 false) [x850,27]
  let x852 := AluOp.apply (.add 32) [D.c.queries,x851]
  let x853 := AluOp.apply (.shr 32 true) [x852,5]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x850) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x851) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x852) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x853) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=pairX D t) rfl ?_
  let x857 := AluOp.apply (.shl 32) [pairX D t,8]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x857) rfl ?_
  let x858 := AluOp.apply (.add 32) [D.c.queries,x857]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x858) rfl ?_
  let x859 := AluOp.apply (.sub 32) [x858,D.c.keys]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x859) rfl ?_
  let x860 := AluOp.apply (.shl 32) [x859,2]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x860) rfl ?_
  let x861 := AluOp.apply (.shr 32 true) [x860,31]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x861) rfl ?_
  let x862 := AluOp.apply (.shr 32 false) [x861,25]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x862) rfl ?_
  let x863 := AluOp.apply (.add 32) [x860,x862]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x863) rfl ?_
  let x864 := AluOp.apply (.shr 32 true) [x863,7]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x864) rfl ?_
  let x865 := AluOp.apply (.max 32 true) [x864,0]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x865) rfl ?_
  let x866 := AluOp.apply (.not 32) [x865]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x866) rfl ?_
  let x867 := AluOp.apply (.setp .gt 32 true) [D.c.queries,4294967295]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x867) rfl ?_
  let x868 := AluOp.apply (.shl 32) [x853,7]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x868) rfl ?_
  let x869 := AluOp.apply (.shl 32) [D.c.queries,2]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x869) rfl ?_
  let x870 := AluOp.apply (.setp .ne 32 false) [x869,x868]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x870) rfl ?_
  let x871 := AluOp.apply (.and 1) [x867,x870]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x871) rfl ?_
  let x872 := AluOp.apply (.selp) [1,0,x871]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x872) rfl ?_
  let x873 := AluOp.apply (.add 32) [x853,x872]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x873) rfl ?_
  have tile : x873 = D.c.tiles :=
    (upper hc (limit:=x873) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).2.2.2
  have first : x865 = firstTile D t :=
    (lower hc hp (first:=x865) rfl rfl rfl rfl rfl rfl rfl rfl rfl).2.1
  have sub : AluOp.apply (.add 32) [x873,x866] = more D t := by
    have ub := (Layout.widths hc).2.2.2.1
    have pos := h.tiles
    unfold x866 more
    unfold work at pos ⊢
    rw [a_not,first,a_add,tile,Nat.mod_eq_of_lt (by omega : firstTile D t < 2^32)]
    omega
  refine Go.alu tx rfl rfl rfl rfl rfl sub ?_
  exact Go.sel (by trivial) (cont _)

/-- Common instruction sequence for a local test followed by an
elected remote arrival, with a resident release at the publishing sites. -/
theorem report_span (h : Active D t) {b : Regs} {pc p d a j z : Nat}
    {y : Src Reg} {rel : Bool}
    (len : pc+6 ≤ 3164) (room : p+8 ≤ 231424) (align : p%8 = 0)
    (wait : backward.line pc =
      (none,.waitLoop .acquire .cta d (.disp 32 32 p) .parity y [] d false (some (.imm 10000000))))
    (elect : backward.line (pc+1) = (none,.elect 100 101 (.imm full)))
    (neg : backward.line (pc+2) = (none,.alu (.not 1) 102 [.reg 101]))
    (branch : backward.line (pc+3) = (some (102,true),.bra j))
    (extra : if rel then j = pc+6 ∧
        backward.line (pc+4) = (none,.fence (.restricted (.sharedCta false)))
      else j = pc+5)
    (arrive : backward.line (j-1) =
      (none,.arrive (.strong (.relaxed,.relaxed) .cluster) .cluster z (.disp a 32 0) (.imm 1) (.imm 0)))
    (baseReg : b.lookup 32 = some (base t))
    (peerReg : b.lookup a = some (1024+p))
    (bit : opd (block t%2*PTX.ctaSharedWindow) b y = some (i%2))
    (dropWait : Keeps ((d,1)::b) b)
    (dropPick : Keeps ((102,ind (¬lane t = leader D t))::(101,ind (lane t = leader D t))::(100,leader D t)::b) b)
    (dropToken : ∀ x, Keeps ((z,x)::b) b) :
    Span t pc j 2 2 b b 1 (report D t pc p i rel) := by
  have size : pc+4 < j := by split at extra <;> omega
  intro n m log f done cont
  rw [show n+(j-pc) = n+(j-(pc+1))+1 by omega]
  have addr : opd (block t%2*PTX.ctaSharedWindow) b (.disp 32 32 p) = some (base t+p) := by
    simp only [opd,baseReg]
    exact congrArg some (ofInt_add (by omega) (h.shared_lt (by omega)))
  unfold report
  refine h.poll (Nat.blt_eq.mpr (by omega)) wait addr bit (h.shared_mbar room align) rfl ?_
  intro _
  refine Go.sel dropWait ?_
  refine Span.run (n:=n) (Span.pick (j:=j) h (Nat.blt_eq.mpr (by omega)) elect neg branch
    (by omega) dropPick ?_) cont
  intro n m log f done cont
  have peer : opd (block t%2*PTX.ctaSharedWindow) b (.disp a 32 0) = some (1024+p) := by
    simp only [opd,peerReg,Option.map_some]
    exact congrArg some (ofInt_add (by omega) (by omega))
  have endStep (l) : (script t done).Walk t (round 2) (n+1) (j-1) m b (vote t p::f) l := by
    have lim : j ≤ 3164 := by split at extra <;> omega
    refine h.arrive (Nat.blt_eq.mpr (by omega)) arrive peer rfl rfl
      (h.mbar_zero room align) (by decide) ?_
    intro u v
    rw [show j-1+1=j by omega]
    exact Go.sel (dropToken _) (cont _)
  cases rel
  · simp only [Bool.false_eq_true,↓reduceIte] at extra
    subst j
    rw [show pc+5-(pc+1+3) = 1 by omega]
    exact endStep _
  simp only [↓reduceIte] at extra
  obtain ⟨rfl,fence⟩ := extra
  rw [show pc+6-(pc+1+3) = 2 by omega]
  refine fixed_step h (Nat.blt_eq.mpr (by omega)) fence (fun _ _ _ _ => rfl)
    (by simp [Simple,residentRelease]) ?_
  exact endStep _

private theorem firstReports (h : Active D t) :
    Span t 1547 1564 2 2 (regs D t) (regs D t) 3 (start D t) := by
  unfold start
  refine Span.thenDo (j:=1559) (w:=2) (c:=regs D t) (x:=2) (y:=1) ?_ ?_ (by decide) (by decide)
  · refine Span.thenDo (j:=1553) (w:=2) (x:=1) (y:=1) (c:=regs D t) ?_ ?_ (by decide) (by decide)
    · exact report_span h (pc:=1547) (p:=0) (rel:=true) (j:=1553)
        (d:=1166) (a:=1139) (z:=1167) (y:=.imm 0) (b:=regs D t) (i:=0)
        (by decide) (by decide) rfl rfl rfl rfl rfl ⟨rfl,rfl⟩ rfl
        rfl rfl rfl (by trivial) (by trivial) (by intro;trivial)
    · exact report_span h (pc:=1553) (p:=16) (rel:=true) (j:=1559)
        (d:=1168) (a:=1140) (z:=1169) (y:=.imm 0) (b:=regs D t) (i:=0)
        (by decide) (by decide) rfl rfl rfl rfl rfl ⟨rfl,rfl⟩ rfl
        rfl rfl rfl (by trivial) (by trivial) (by intro;trivial)
  · exact report_span h (pc:=1559) (p:=320) (rel:=false) (j:=1564)
      (d:=1170) (a:=1142) (z:=1171) (y:=.imm 0) (b:=regs D t) (i:=0)
      (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (by trivial) (by trivial) (by intro;trivial)

private def flipped (D : Setup S) (t : S.Thread) (i : Nat) : Regs :=
  (1172,(i+1)%2)::(1173,i)::regs D t

theorem advance (h : Active D t) :
    Span t 1568 1586 2 2 (cursor D t i) (flipped D t i) 3 (step D t i) := by
  have qt : Span t 1568 1573 2 2 (cursor D t i) (cursor D t i) 1
      (report D t 1568 304 i false) :=
    report_span h (pc:=1568) (p:=304) (rel:=false) (j:=1573)
      (d:=1175) (a:=1141) (z:=1176) (y:=.reg 1172) (b:=cursor D t i) (i:=i)
      (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (by trivial) (by trivial) (by intro;trivial)
  have q : Span t 1574 1580 2 2 (flipped D t i) (flipped D t i) 1
      (report D t 1574 0 (i+1) true) :=
    report_span h (pc:=1574) (p:=0) (rel:=true) (j:=1580)
      (d:=1177) (a:=1139) (z:=1178) (y:=.reg 1172) (b:=flipped D t i) (i:=i+1)
      (by decide) (by decide) rfl rfl rfl rfl rfl ⟨rfl,rfl⟩ rfl
      rfl rfl rfl (by trivial) (by trivial) (by intro;trivial)
  have g : Span t 1580 1586 2 2 (flipped D t i) (flipped D t i) 1
      (report D t 1580 16 (i+1) true) :=
    report_span h (pc:=1580) (p:=16) (rel:=true) (j:=1586)
      (d:=1179) (a:=1140) (z:=1180) (y:=.reg 1172) (b:=flipped D t i) (i:=i+1)
      (by decide) (by decide) rfl rfl rfl rfl rfl ⟨rfl,rfl⟩ rfl
      rfl rfl rfl (by trivial) (by trivial) (by intro;trivial)
  intro n m log f done cont
  rw [step,List.append_assoc,List.append_assoc]
  refine Span.run (n:=n+13) qt ?_
  intro l
  refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd i) ?_
  refine Go.sel (b':=flipped D t i) (by trivial) ?_
  refine Span.run (n:=n+6) q ?_
  intro l
  exact Span.run (n:=n) g cont

private theorem lastReport (h : Active D t) :
    Span t 1589 1595 2 2 (cursor D t i) (cursor D t i) 1 (endTile D t i) :=
  report_span h (pc:=1589) (p:=304) (rel:=true) (j:=1595)
      (d:=1182) (a:=1141) (z:=1183) (y:=.reg 1172) (b:=cursor D t i) (i:=i)
      (by decide) (by decide) rfl rfl rfl rfl rfl ⟨rfl,rfl⟩ rfl
    rfl rfl rfl (by trivial) (by trivial) (by intro;trivial)

theorem loop (h : Active D t) (len : i+k+1 = more D t)
    (cont : ∀ j l, (script t done).Walk t (round 2) n 1589 j (cursor D t (more D t)) f l) :
    (script t done).Walk t (round 2) (n+21*(k+1)) 1568 m (cursor D t i)
      (rounds D t i (k+1) ++ f) log := by
  induction k using Nat.strong_induction_on generalizing i m log with
  | ind k ih =>
    rw [show n+21*(k+1) = n+21*k+21 by omega]
    have adv : rounds D t i (k+1) = step D t i ++ rounds D t (i+1) k := by
      simp only [rounds,List.range'_succ,List.flatMap_cons]
    rw [adv,List.append_assoc]
    refine Span.run (n:=n+21*k+3) (advance h) ?_
    intro l
    have small := (amount h).2
    have next : AluOp.apply (.add 32) [i,1] = i+1 := Nat.mod_eq_of_lt (by omega)
    refine Go.alu h.text rfl rfl rfl rfl rfl next ?_
    have ne : AluOp.apply (.setp .ne 32 false) [i+1,more D t] = ind (k ≠ 0) := by
      rw [a_ne,Nat.mod_eq_of_lt (by omega : i+1 < 2^32),
        Nat.mod_eq_of_lt (by omega : more D t < 2^32)]
      unfold ind
      split <;> split <;> omega
    refine Go.alu h.text rfl rfl rfl rfl rfl ne ?_
    cases k with
    | zero =>
      refine Go.past h.text rfl rfl (w:=ind (0 ≠ 0)) rfl (by decide) ?_
      have tail := cont (m+3) l
      rw [←len,Nat.add_zero] at tail
      exact Go.sel (by trivial) tail
    | succ r =>
      refine Go.taken h.text rfl rfl (w:=ind (r+1 ≠ 0)) rfl (by simp [ind]) ?_
      refine Go.sel (b':=cursor D t (i+1)) (by trivial) ?_
      exact ih r (by omega) (by omega)

theorem run (h : Active D t) (_odd : block t%2 ≠ 0)
    (cont : ∀ j l, (script t done).Walk t (round 2) n 1595 j (held D t) f l) :
    (script t done).Walk t (round 2) (n+cost D t) 1516 m (held D t)
      (program D t ++ f) log := by
  have tail (j : Nat) (l : List Record) :
      (script t done).Walk t (round 2) (n+6) 1589 j (cursor D t (more D t)) (endTile D t (more D t) ++ f) l :=
    Span.run (n:=n) (lastReport h) fun _ => Go.sel (by trivial) (cont _ _)
  simp only [program,List.append_assoc,cost,← Nat.add_assoc]
  refine Span.run (n:=n+6+21*more D t+21) (setup h) ?_
  intro l
  refine Span.run (n:=n+6+21*more D t+4) (firstReports h) ?_
  intro l
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  have test : AluOp.apply (.setp .lt 32 true) [more D t,1] = ind (more D t = 0) := by
    have bound := (amount h).2
    rw [a_lts,signed_nat (by omega),signed_nat (by decide)]
    unfold ind
    split <;> split <;> omega
  refine Go.alu h.text rfl rfl rfl rfl rfl test ?_
  cases eq : more D t with
  | zero =>
    refine Go.taken h.text rfl rfl (w:=ind (0 = 0)) rfl (by decide) ?_
    have stop := tail (m+0+3) l
    rw [eq] at stop
    exact Go.sel (by trivial) stop
  | succ r =>
    refine Go.past h.text rfl rfl (w:=ind (r+1 = 0)) rfl (by simp [ind]) ?_
    refine Go.sel (b':=cursor D t 0) (by trivial) ?_
    refine loop h (by omega) ?_
    intro j l
    rw [←eq]
    exact tail j l

theorem agree (D : Setup S) (e : SameWarp t u) :
    (program D t).filterMap point = (program D u).filterMap point := by
  have one (pc p i : Nat) (r : Bool) :
      (report D t pc p i r).filterMap point = (report D u pc p i r).filterMap point := by
    cases r <;> simp only [report,picked,gate_points,Act.poll,vote,Act.signal,fixed,
      List.filterMap_cons,List.filterMap_nil,point,elect,together,ite_self,↓reduceIte,
      Bool.false_eq_true,List.nil_append,List.cons_append]
  have many (is : List Nat) :
      (is.flatMap (step D t)).filterMap point = (is.flatMap (step D u)).filterMap point := by
    induction is with
    | nil => rfl
    | cons i is ih => simp only [List.flatMap_cons,List.filterMap_append,ih,step,one]
  simp only [program,rounds,start,endTile,List.filterMap_append,one,many,more,work_eq D e.2.1]

end Lachesis.Backward.Main.Issuer.Odd
#print axioms Lachesis.Backward.Main.Issuer.Odd.run
#print axioms Lachesis.Backward.Main.Issuer.Odd.agree
