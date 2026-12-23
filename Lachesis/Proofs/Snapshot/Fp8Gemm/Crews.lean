import Proofs.Snapshot.Fp8Gemm.Named.Ledger
import Proofs.Snapshot.Fp8Gemm.View

/-! # The kernel's two named barriers

Barrier 6 meets once: the MMA warp arrives when it has allocated, the four epilogue warps wait. Barrier 1 is the
epilogue's own. Every use of either reads its number and count from two constants set just before it. -/
namespace Lachesis.Gemm.Crews
open Front Project Flow Named

/-- The site, its form, and the registers of its number and count. -/
def table : List (Nat × Nat × Nat × Bool) :=
  [(817,681,682,false),(1086,906,907,true),(1350,1092,1093,true),(1491,1247,1248,true),(1501,1252,1253,true),
    (1601,1368,1369,true),(1612,1374,1375,true),(1712,1490,1491,true),(1723,1496,1497,true),(1829,1616,1617,true),
    (1842,1624,1625,true)]

def six (p : Nat) : Bool := p == 817 || p == 1086
def number (p : Nat) : Nat := if six p then 6 else 1
def count (p : Nat) : Nat := if six p then 160 else 128

def good (code : List Flow.Line) : Nat × Nat × Nat × Bool → Bool
  | (p,a,n,wait) => code[p-2]? == some (none,.alu .mov a [.imm (number p)]) &&
      code[p-1]? == some (none,.alu .mov n [.imm (count p)]) &&
      code[p]? == some (none,.bar (.reg a) (.reg n) (if wait then .sync else .arrive)) &&
      Interval.check ⟨p-1,p,[a]⟩ code && Interval.check ⟨p,p,[n]⟩ code

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem sites : table.all (good program.body) = true := by by_reduction

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem all : program.body.zipIdx.all (fun (l,p) => match l.2 with
    | .bar .. => (table.map (·.1)).contains p | _ => true) = true := by by_reduction

set_option maxRecDepth 64000 in
theorem once : Interval.check ⟨0,817,[]⟩ program.body := by by_reduction

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (v : View h runs G) {t : Thread ℓ} {u : Fin ℓ.nctas} {i j k : Nat}
local notation "X" => v.run t
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- The operands of a named barrier at any issued state. -/
theorem operands (live : k ≤ (runs t).length) {g : Guard Nat} {x n : Src Nat} {f : BarForm Nat}
    (site : program.body[((X).st k).pc]? = some (g,Instr.bar x n f)) :
    ((X).st k).val Eₜ x = some (number ((X).st k).pc) ∧ ((X).st k).val Eₜ n = some (count ((X).st k).pc) ∧
      f = if ((X).st k).pc = 817 then .arrive else .sync := by
  generalize eq : ((X).st k).pc = p at site ⊢
  have mem := List.all_eq_true.mp all ((g,.bar x n f),p) (List.mk_mem_zipIdx_iff_getElem?.2 site)
  simp only [List.contains_iff_mem,List.mem_map] at mem
  obtain ⟨⟨p',r,m,w⟩,hr,rfl⟩ := mem
  have ok := List.all_eq_true.mp sites _ hr
  simp only [good,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨first,second⟩,third⟩,keepA⟩,keepN⟩ := ok
  cases site.symm.trans third
  have two : 2 ≤ p' ∧ w = (p' != 817) := by
    revert hr; unfold table; intro hr
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,_,_,rfl⟩ := h <;> decide
  rw [show p'-1 = p'-2+1 by omega] at keepA
  rw [show p' = p'-1+1 by omega] at keepN
  refine ⟨?_,?_,?_⟩
  · exact (X).calculate (xs:=[number p']) (v.start t) rfl live keepA first (by omega) (by omega) (fun _ _ _ => rfl)
  · have := (X).calculate (xs:=[count p']) (v.start t) rfl live (q := p'-1+1) keepN second (by omega) (by omega)
      (fun _ _ _ => rfl)
    exact this
  obtain rfl := two.2
  by_cases e : p' = 817 <;> simp [e]

/-- The threads that use a barrier: the epilogue's, and at barrier 6 the MMA warp's. -/
def uses (six : Bool) (t : Nat) : Bool := 4 ≤ t/32 || six && t/32 == 0

def seats (u : Fin ℓ.nctas) (six : Bool) : Finset (Thread ℓ) :=
  (Finset.univ.filter fun t : Fin ℓ.nthreads => uses six t).map ⟨(u,·),fun _ _ e => (Prod.mk.inj e).2⟩

theorem mem_seats {six : Bool} : t ∈ seats u six ↔ t.1 = u ∧ uses six t.2 := by
  simp only [seats,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨rfl,hx⟩
  exact fun ⟨e,hx⟩ => ⟨t.2,hx,Prod.ext e.symm rfl⟩

include h in
theorem card (six : Bool) : (seats (ℓ := ℓ) u six).card = if six then 160 else 128 := by
  have all : ∀ m, m = 256 → ((Finset.univ : Finset (Fin m)).filter fun t : Fin m => uses six t.val).card =
      if six then 160 else 128 := by
    rintro _ rfl
    cases six <;> decide +kernel
  rw [seats,Finset.card_map]
  exact all _ (Scheduler.threads h)

def name (six : Bool) : BarId := if six then 6 else 1

/-- A used barrier site belongs to its role. -/
theorem role {r : StepOut Loc} (row : (runs t)[k]? = some r) (ne : r ≠ ⟨[],[]⟩)
    (pc : (table.map (·.1)).contains ((X).st k).pc) :
    ((X).st k).pc = 817 ∧ t.2.val/32 = 0 ∨ ((X).st k).pc ≠ 817 ∧ 4 ≤ t.2.val/32 := by
  obtain ⟨_,s⟩ := (v.log t).chose
  have high : 817 ≤ ((X).st k).pc ∧ ((X).st k).pc < 1853 := by
    simp only [table,List.map_cons,List.map_nil,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at pc
    omega
  obtain ⟨_,left,right⟩ := s.range (by omega) high.2 row ne
  revert left right
  unfold job
  split_ifs <;> simp only [Job.beginAt,Job.finish,Reader.sites] <;> intro left right <;>
    simp only [table,List.map_cons,List.map_nil,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at pc <;>
    omega

include h in
theorem whole : ℓ.nthreads % 32 = 0 := by rw [Scheduler.threads h]

theorem forms (p : Nat) (g : Guard Reg) (x n : Src Reg) (f : BarForm Reg)
    (site : program.body[p]? = some (g,.bar x n f)) : f = .sync ∨ f = .arrive := by
  have mem := List.all_eq_true.mp all ((g,.bar x n f),p) (List.mk_mem_zipIdx_iff_getElem?.2 site)
  simp only [List.contains_iff_mem,List.mem_map] at mem
  obtain ⟨⟨p',r,m,w⟩,hr,rfl⟩ := mem
  have ok := List.all_eq_true.mp sites _ hr
  simp only [good,Bool.and_eq_true,beq_iff_eq] at ok
  cases site.symm.trans ok.1.1.2
  cases w <;> simp

/-- What a record touching a named barrier's word is. -/
theorem touched {s : Bool} {r : StepOut Loc} {w : Bool} (row : (runs t)[k]? = some r)
    (hit : Touch r (.bar u (name s)) w) :
    t.1 = u ∧ six ((X).st k).pc = s ∧ (table.map (·.1)).contains ((X).st k).pc ∧ ∃ mt a b,
      r = ⟨syncEvs Eₜ ((X).st k) (name s).val false mt ++
        barEvs (.bar u (name s)) ((if s then 160 else 128),none) 0 (if s then 160 else 128) 1
          (((X).st k).pc != 817) a b,[]⟩ ∧ ((X).st (k+1)).pc = ((X).st k).pc+1 := by
  have live : k < (runs t).length := (List.getElem?_eq_some_iff.mp row).1
  have valid : Valid Eₜ ((X).st k) r ((X).st (k+1)) := by
    rcases (X).step row with ok|⟨_,rfl,_⟩
    · exact ok
    cases hit <;> contradiction
  obtain ⟨here,g,x,n,f,mt,m,c,a,b,site,which,number',count',rfl,next⟩ := Named.record forms valid hit
  obtain ⟨hx,hn,rfl⟩ := operands v live.le site
  have mem := List.all_eq_true.mp all ((g,.bar x n _),((X).st k).pc) (List.mk_mem_zipIdx_iff_getElem?.2 site)
  have six' : six ((X).st k).pc = s := by
    simp only [TState.barId,hx,Option.bind_eq_bind,Option.bind_some] at which
    unfold number at which
    cases s <;> cases e : six ((X).st k).pc <;> simp [name,e] at which ⊢
  cases hn.symm.trans number'
  have num : count ((X).st k).pc = if s then 160 else 128 := by rw [count,six']
  have w1 : weight Eₜ = 1 := by
    unfold weight
    rw [Warp.peers (whole (h := h)) t]
    split <;> rfl
  have cnt : c = if s then 160 else 128 := by
    rw [num] at count'
    cases s <;> simpa [Env.barCount,eq_comm] using count'
  refine ⟨Fin.ext here,six',mem,mt,a,b,?_,next⟩
  rw [w1,cnt,num]
  have wait : ((if ((X).st k).pc = 817 then BarForm.arrive else BarForm.sync : BarForm Reg) != .arrive) = (((X).st k).pc != 817) := by
    by_cases e : ((X).st k).pc = 817 <;> simp [e]
  rw [wait]
  cases s <;> rfl

theorem waiting {s : Bool} : Waits runs u (name s) t k ↔ Hit runs u (name s) t k ∧ ((X).st k).pc ≠ 817 := by
  constructor
  · rintro ⟨r,row,hit⟩
    obtain ⟨_,_,_,mt,x,y,rfl,_⟩ := touched v row hit
    have ne : ((X).st k).pc ≠ 817 := by
      intro e
      cases hit with
      | own hs ha m w =>
        simp only [syncEvs,barEvs,e,bne_self_eq_false,Bool.false_eq_true,ite_false,List.append_nil,List.cons_append,
          List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hs
        rcases hs with rfl|rfl|rfl <;> simp [meetEv] at ha <;> subst ha <;> simp [Op.writes,Warp.env_meet] at m w
      | unit hu => cases hu
    refine ⟨⟨_,row,.own (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton.2 rfl)))
      (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) rfl⟩,ne⟩
  rintro ⟨⟨r,row,hit⟩,ne⟩
  obtain ⟨_,_,_,mt,x,y,rfl,_⟩ := touched v row hit
  refine ⟨_,row,.own (a := ⟨_,.read (.strong .acquire .cta) (.wait (.past x.phase)) y⟩)
    (List.mem_append_right _ (List.mem_append_right _ ?_)) (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) rfl⟩
  rw [show (((X).st k).pc != 817) = true by simpa using ne]
  exact List.mem_singleton.2 rfl

include v in
theorem crew (u : Fin ℓ.nctas) (s : Bool) :
    Crew runs u (name s) (seats u s) (if s then 160 else 128) := by
  refine ⟨⟨by cases s <;> decide,card (h := h) s⟩,?_,?_,?_,fun w => (waiting v).mp w |>.1,?_⟩
  · rintro t i ⟨r,row,hit⟩
    obtain ⟨here,kind,site,_,_,_,rfl,_⟩ := touched v row hit
    refine mem_seats.mpr ⟨here,?_⟩
    rw [← kind,uses,six]
    rcases role v row (by simp [syncEvs]) site with ⟨pc,w⟩|⟨_,w⟩
    · simp [w,pc]
    simp [w]
  · rintro t i ⟨r,row,hit⟩
    obtain ⟨_,_,_,mt,x,y,rfl,_⟩ := touched v row hit
    refine ⟨_,x,row,rfl,rfl,?_⟩
    intro k j a ha mem wr
    simp only [syncEvs,barEvs,List.cons_append,List.nil_append] at ha
    match k with
    | 0 =>
      match j with
      | 0 => simp [meetEv] at ha
      | 1 => simp at ha; subst ha; simp [Warp.env_meet] at mem
      | j+2 => simp at ha
    | 1 =>
      match j with
      | 0 => simp at ha; subst ha; simp [Op.writes] at wr
      | j+1 => simp at ha
    | 2 =>
      match j with
      | 0 => exact ⟨rfl,rfl⟩
      | j+1 => simp at ha
    | k+3 =>
      by_cases e : ((v.run t).st i).pc = 817
      · simp [e] at ha
      match k,j with
      | 0,0 => simp [e] at ha; subst ha; simp [Op.writes] at wr
      | 0,j+1 => simp [e] at ha
      | k+1,j => simp [e] at ha
  · intro t i r a w row shape
    obtain ⟨⟨r',row',hit⟩,ne⟩ := (waiting v).mp w
    cases row.symm.trans row'
    obtain ⟨_,_,_,mt,x,y,rfl,_⟩ := touched v row hit
    have same : x = a := by
      have := shape.own
      simp only [syncEvs,barEvs,List.cons_append,List.nil_append,List.getElem?_cons_succ,List.getElem?_cons_zero,
        Option.some.injEq,arrival,List.cons.injEq,Ev.acc.injEq,Access.mk.injEq,Op.rmw.injEq,and_true,true_and] at this
      exact this
    subst same
    refine ⟨y,?_⟩
    simp only [syncEvs,barEvs,List.cons_append,List.nil_append,List.getElem?_cons_succ]
    rw [show (((v.run t).st i).pc != 817) = true by simpa using ne]
    rfl
  intro t i j hi hj lt
  refine (waiting v).mpr ⟨hi,fun first => ?_⟩
  obtain ⟨r,row,hit⟩ := hi
  obtain ⟨r',row',hit'⟩ := hj
  have live := (List.getElem?_eq_some_iff.mp row').1
  obtain ⟨_,_,site,_,_,_,rfl,_⟩ := touched v row' hit'
  obtain ⟨_,_,_,_,_,_,rfl,next⟩ := touched v row hit
  have one := role v row (by simp [syncEvs]) (by rw [first]; decide)
  have two := role v row' (by simp [syncEvs]) site
  have := (v.run t).past_head once (k := i+1) (j := j) (by omega) lt live.le
  omega

end Lachesis.Gemm.Crews
