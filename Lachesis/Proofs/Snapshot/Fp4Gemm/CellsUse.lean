import Proofs.Snapshot.Fp4Gemm.CellsGates
import Proofs.Snapshot.Fp4Gemm.CellsCalls
import Proofs.Snapshot.Fp4Gemm.ValidAlloc

/-! # Every access of a cell of Tensor Memory

A cell is granted once to both CTAs of a pair and freed once by its own. In between it is an accumulator's, which the lead's
multiplies of a turn add to and an epilogue lane then loads, or holds a scale factor, which a step's copy brings and its
multiplies read. `Acc` numbers these uses, and `cover` says that there are no others. -/
namespace Lachesis.Fp4.Cells
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t s : Thread ℓ}

/-- Access `y` of the `q`-th unit that the lead starts at line `n` of step `k` of turn `i`, issuing `o`. -/
structure Work (T : Tale v (fun t => (runs t).length) wins) (t : Thread ℓ) (i k n q : Nat) (o : AsyncOp) (e : E) (y : Access Loc E .unit) : Prop where
  lead : Lead t (wins t)
  step : k < steps ℓ
  made : ∃ m r g, Did T t ⟨1,i,1,k,n⟩ m r ∧ v.name g = .own t m 0 q ∧ G.ev g = .own t (t,m) 0 (.issue o) ∧ G.ev e = .unit g y

/-- What the `j`-th multiply of a turn issues. -/
abbrev sumOp (i j : Nat) : AsyncOp := .mma (208 * (i % 2)) (256,256)

/-- The uses of cell `(u,a,b)`, by turn: an accumulator's are numbered by the turns of the launch, a factor's by its steps. -/
inductive Acc (T : Tale v (fun t => (runs t).length) wins) (u a b : Nat) : WithTop Nat → E → Prop
  | grant {t : Thread ℓ} {m : Nat} {r : StepOut Loc} {fp : List Loc} {y : Val} {e : E} (did : Did T t ⟨0,0,0,0,643⟩ m r) (zero : t.2.val = 0)
      (even : rank t = 0) (home : u / 2 = pair t) (name : v.name e = .own t m 4 0) (ev : G.ev e = .own t (t,m) 4 (.acc ⟨fp,.rmw .weak (.alloc 0 16) none y⟩)) : Acc T u a b 0 e
  | sum {t : Thread ℓ} {i k j n q : Nat} {e : E} {y : Access Loc E .unit} (at_ : sums[j]? = some n) (work : Work T t i k n q (sumOp i j) e y)
      (two : q < 2) (home : u = 2 * pair t + q) (col : 208 * (i % 2) ≤ b ∧ b < 208 * (i % 2) + 256)
      (op : (∃ w : Nat, y.op = .write .weak w) ∨ ¬(j = 0 ∧ k = 0) ∧ ∃ w, y.op = .read .weak (.feed .acc) w) : Acc T u a b ((2*i+1 : Nat) : WithTop Nat) e
  | load {t : Thread ℓ} {i k m : Nat} {r : StepOut Loc} {e g : E} {y : Val} (low : kind t < 4) (home : t.1.val = u) (did : Did T t ⟨1,i,1,k,734⟩ m r) (few : k < 8)
      (issue : G.ev g = .own t (t,m) 0 (.issue .tcLd)) (ev : G.ev e = .unit g ⟨[.cell u a b],.read .weak (.feed .tmem) y⟩)
      (col : 208 * (i % 2) + 32 * strip i k ≤ b ∧ b < 208 * (i % 2) + 32 * strip i k + 32) : Acc T u a b ((2*i+2 : Nat) : WithTop Nat) e
  | fill {t : Thread ℓ} {i k q n x : Nat} {e : E} {y : Access Loc E .unit} (at_ : fills[q]? = some n) (work : Work T t i k n x (.tcCp true) e y)
      (home : u / 2 = pair t) (unit : x = 4 * (u % 2) + a / 32) (col : 464 + 4 * q ≤ b ∧ b < 464 + 4 * q + 4)
      (whole : Covers (G.fp e) u fun a' b => a' / 32 = a / 32 ∧ 464 + 4 * q ≤ b ∧ b < 464 + 4 * q + 4)
      (op : ∃ w, y.op = .copy w ∧ G.Reads w) : Acc T u a b ((2*(i * steps ℓ + k)+1 : Nat) : WithTop Nat) e
  | use {t : Thread ℓ} {i k j n q : Nat} {e : E} {y : Access Loc E .unit} (at_ : sums[j]? = some n) (work : Work T t i k n q (sumOp i j) e y)
      (home : u / 2 = pair t) (col : 464 + 4 * j ≤ b ∧ b < 464 + 4 * j + 4 ∨ 480 + 8 * j ≤ b ∧ b < 480 + 8 * j + 8)
      (op : ∃ w, y.op = .read .weak (.feed .tmem) w) : Acc T u a b ((2*(i * steps ℓ + k)+2 : Nat) : WithTop Nat) e
  | free {t : Thread ℓ} {m : Nat} {r : StepOut Loc} {fp : List Loc} {y : Val} {e : E} (did : Did T t (farewell t 881) m r) (zero : t.2.val = 0)
      (home : t.1.val = u) (name : v.name e = .own t m 2 1) (ev : G.ev e = .own t (t,m) 2 (.acc ⟨fp,.rmw .weak (.dealloc 0 16) none y⟩)) : Acc T u a b ⊤ e

/-- An issue of a record that issues one thing `n` times. -/
theorem replicate_at {A : Type} {x : A} {n q : Nat} (h : q < n) : (([List.replicate n x] : List (List A))[0]?).bind (·[q]?) = some x := by
  change (List.replicate n x)[q]? = _
  rw [List.getElem?_replicate,ite_eq_left h]

/-- The three steps of the allocator start no unit. -/
theorem steps_quiet {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L} {rank tid c i k p : Nat} {x : Nat → Nat} (line : p = 643 ∨ p = 872 ∨ p = 881)
    (run : Took e s (call ℓ rank tid c i k x p) r z) : r.unit = [] := by
  have done {i : Instr Nat} {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))}
      (h : tcStep e s i x mt rest after = some (r,z)) : r.unit = [] := by
    obtain ⟨_,_,⟨_,rfl,_⟩ | ⟨_,rfl,_⟩⟩ := tcStep_cases h <;> rfl
  rcases line with rfl | rfl | rfl
  · have run : Took e s (.alloc (.imm (place rank hand)) (.imm 512)) r z := run
    obtain ⟨_,step⟩ := run
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,step⟩ := step
    exact done step
  · have run : Took e s .relinquish r z := run
    obtain ⟨_,step⟩ := run
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,step⟩ := step
    exact done step
  · have run : Took e s (.dealloc (.imm 0) (.imm 512)) r z := run
    obtain ⟨_,step⟩ := run
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,_,_,step⟩ := step
    exact done step

/-- **Every access of a cell has its turn.** -/
theorem cover (W : Whole T) {u a b : Nat} {e : E} (at_ : G.In e (.cell u a b)) (mem : G.IsMemOp e) (init : ¬G.IsInit e) : a < 128 ∧ ∃ n, Acc T u a b n e := by
  have h := T.host
  obtain ⟨t,m,p,r,did,_,st⟩ := place_at T mem init at_
  have row := did.row
  obtain ⟨_,hit⟩ := st.touch
  have five (n : Nat) : n % 5 < 5 := Nat.mod_lt _ (by decide)
  cases st with
  | @own st j x name ev hx hm =>
    obtain ⟨fp,op⟩ := x
    obtain ⟨_,⟨zero,line,even,home,rfl,rfl,_,rfl⟩ | ⟨zero,line,rfl,rfl,rfl,_,rfl⟩,low,_⟩ := ((Valid.kinds_of W.total did).own hx).at_ hm
    · obtain rfl := did.at_line.1 line
      exact ⟨low,_,.grant did zero even home name ev⟩
    · obtain rfl := did.at_line.2.2 line
      exact ⟨low,_,.free did zero rfl name ev⟩
  | @unit q j x g y name at' ev iss eq hm =>
    obtain ⟨us,hu,hx⟩ := Option.bind_eq_some_iff.mp at'
    obtain ⟨fpe,ope⟩ := Access.mk.inj eq
    have run := did.took
    have line : p.pc ∈ fills ++ sums ∨ p.pc = 734 := by
      have := call_away (ℓ := ℓ) (rank := rank t) (tid := t.2.val) (c := pair t) (i := p.i) (k := stepAt (role t true) ℓ p) (p := p.pc) (x := data ((v.run t).st m))
      change (Tensor.away (callAt t p (data ((v.run t).st m))) || (callAt t p (data ((v.run t).st m)) matches .createPolicy ..) || _ || _) = true at this
      simp only [Bool.or_eq_true,List.contains_iff_mem] at this
      rcases this with ((a | a) | a) | a
      · rw [Tensor.only rfl hit run] at a; cases a
      · generalize callAt t p (data ((v.run t).st m)) = i at a run
        cases i <;> try cases a
        obtain ⟨_,step⟩ := run
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
        obtain ⟨_,_,_,_,rfl,_⟩ := step
        simp at hu
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at a
        rcases a with a | a
        · exact .inr a
        · rw [steps_quiet a run] at hu; simp at hu
      · exact .inl a
    rcases line with line | line
    · obtain ⟨lead,hi,hk,place⟩ := made_work line did.made
      rcases List.mem_append.mp line with line | line
      · obtain ⟨c,hc⟩ := List.mem_iff_getElem?.mp line
        have few : c < 12 := (List.getElem?_eq_some_iff.mp hc).1
        rw [place] at did run
        rw [fill_call hc] at run
        obtain ⟨own,_,each⟩ := h.copies_units few run
        obtain ⟨src,w,dst,rfl,out,cells⟩ := each q us hu
        have x' : x = ⟨dst,.copy 0⟩ := by
          rcases j with _ | _ | j <;> simp at hx
          · subst hx; obtain ⟨_,_,e⟩ := out _ hm; cases e
          · exact hx.symm
        subst x'
        obtain ⟨a',b',e,low,ha,hb⟩ := (cells _).mp hm
        cases e
        have q8 : q < 8 := by have := (List.getElem?_eq_some_iff.mp hu).1; omega
        obtain ⟨w,op⟩ := op_copy ope
        rw [op] at ope
        obtain ⟨b,g',y',hb',_,ev',_,op'⟩ := did.unit (e := w) (q := q) (j := 0) (by simpa [Op.mapR] using ope)
        rw [hu] at hb'
        obtain rfl := Option.some.inj hb'
        refine ⟨low,_,.fill hc ⟨lead,hk,m,r,g,did,iss,v.index.own iss row ?_,ev⟩ (by omega) (by omega) hb ?_ ⟨w,op,?_⟩⟩
        · rw [own]; exact replicate_at q8
        · rw [Exec.fp,ev]; dsimp only; rw [fpe,ha]; exact cells
        · rw [Exec.Reads,Exec.acc?,ev']; dsimp only; rw [op_read op']; rfl
      · obtain ⟨c,hc⟩ := List.mem_iff_getElem?.mp line
        have few : c < 4 := (List.getElem?_eq_some_iff.mp hc).1
        rw [place] at did run
        rw [sum_call hc] at run
        obtain ⟨own,two,each⟩ := h.multiply_units (five _) few (show 464 + 4 * c + 4 ≤ 512 by omega) (show 480 + 8 * c + 8 ≤ 512 by omega) run
        obtain ⟨_,_,_,all⟩ := each q us hu
        have q2 : q < 2 := by have := (List.getElem?_eq_some_iff.mp hu).1; omega
        have work : Work T t p.i p.k p.pc q (sumOp p.i c) e y := ⟨lead,hk,m,r,g,did,iss,v.index.own iss row (by rw [own]; exact replicate_at q2),ev⟩
        rcases all x (List.mem_of_getElem? hx) with ⟨_,_,_,out⟩ | ⟨op,cells⟩ | ⟨⟨w,op⟩,cells⟩
        · obtain ⟨_,_,e⟩ := out _ hm; cases e
        · obtain ⟨a',b',e,low,hb⟩ := (cells _).mp hm
          cases e
          refine ⟨low,_,.sum hc work q2 rfl hb ?_⟩
          rcases op with ⟨w,op⟩ | ⟨on,w,op⟩
          · rw [op] at ope; exact .inl ⟨w,op_write ope⟩
          · rw [op] at ope; exact .inr ⟨by rintro ⟨rfl,z⟩; simp [z] at on,w,op_read ope⟩
        · rw [op] at ope
          refine ⟨?_,_,.use hc work ?_ ?_ ⟨w,op_read ope⟩⟩
          · rcases cells with cells | cells <;> obtain ⟨_,_,e,low,_⟩ := (cells _).mp hm <;> cases e <;> exact low
          · rcases cells with cells | cells <;> obtain ⟨_,_,e,_⟩ := (cells _).mp hm <;> cases e <;> omega
          · rcases cells with cells | cells <;> obtain ⟨_,_,e,_,_⟩ := (cells _).mp hm <;> cases e <;> omega
    · obtain ⟨low,hi,hk,place⟩ := made_strip line did.made
      rw [place] at did run
      have lane := Stage.low_warp h low
      have col : strip p.i p.k < 8 := by unfold strip; split <;> omega
      obtain ⟨own,one,each⟩ := strip_units col lane did.clean run
      obtain ⟨w,b',rfl,lo,hi⟩ := each us (List.mem_of_getElem? hu) x (List.mem_of_getElem? hx)
      cases List.mem_singleton.mp hm
      obtain rfl : q = 0 := by have := (List.getElem?_eq_some_iff.mp hu).1; omega
      obtain ⟨fp',op'⟩ := y
      dsimp only at fpe ope
      subst fpe
      cases op_read ope
      exact ⟨lane,_,.load low rfl did hk (v.index.own iss row (by rw [own]; rfl)) ev ⟨lo,hi⟩⟩

end Lachesis.Fp4.Cells
