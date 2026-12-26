import Kernels.GemmFp4.CellLanes
import Kernels.GemmFp4.StageBar

/-! # Numbering accesses to accumulator and scale cells -/
namespace Lachesis.GemmFp4.Cells
open Front Static Warp Exec Stall
open Flow (Took State)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {nm : E → Name (Thread ℓ) Loc}
  (adm : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : (ℓ.prog text.program).Executes runs G) (ad : G.Admitted)
  (key : ∀ e, (ℓ.prog text.program).evAt runs (nm e) = some ((G.ev e).mapE nm))
  (inj : Function.Injective nm)
  (total : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, nm e = v)
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b : Nat} {p p' : Spot}
  {e f g g' x y w : E} {o o' : AsyncOp} {X Y : Access Loc E .unit} {r r' : StepOut Loc}

/-- Access `y` of the `q`-th unit that the lead starts at line `n` of step `k` of turn `i`, issuing `o`. -/
structure Work (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (runs : Thread ℓ → List (StepOut Loc)) (nm : E → Name (Thread ℓ) Loc) (t : Thread ℓ) (i k n q : Nat) (o : AsyncOp) (e : E) (y : Access Loc E .unit) : Prop where
  lead : Lead t (wins ℓ t)
  step : k < steps ℓ
  made : ∃ m r g, Did runs t ⟨1,i,1,k,n⟩ m r ∧ nm g = .own t m 0 q ∧ G.ev g = .own t (t,m) 0 (.issue o) ∧ G.ev e = .unit g y

/-- What the `j`-th multiply of a turn issues. -/
abbrev sumOp (i _j : Nat) : AsyncOp := .mma (208 * (i % 2)) (256,256)

/-- The uses of cell `(u,a,b)`, by turn: an accumulator's are numbered by the turns of the launch, a factor's by its steps. -/
inductive Acc (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (runs : Thread ℓ → List (StepOut Loc)) (nm : E → Name (Thread ℓ) Loc) (u a b : Nat) : Nat → E → Prop
  | sum {t : Thread ℓ} {i k j n q : Nat} {e : E} {y : Access Loc E .unit} (at_ : sums[j]? = some n) (work : Work G runs nm t i k n q (sumOp i j) e y)
      (two : q < 2) (home : u = 2 * pair t + q) (col : 208 * (i % 2) ≤ b ∧ b < 208 * (i % 2) + 256)
      (op : (∃ w : Nat, y.op = .write .weak w) ∨ ¬(j = 0 ∧ k = 0) ∧ ∃ w, y.op = .read .weak (.feed .acc) w) : Acc G runs nm u a b (2*i+1) e
  | load {t : Thread ℓ} {i k m : Nat} {r : StepOut Loc} {e g : E} {y : Val} (low : kind t < 4) (home : t.1.val = u) (did : Did runs t ⟨1,i,1,k,734⟩ m r) (few : k < 8)
      (issue : G.ev g = .own t (t,m) 0 (.issue .tcLd)) (ev : G.ev e = .unit g ⟨[.cell u a b],.read .weak (.feed .tmem) y⟩)
      (col : 208 * (i % 2) + 32 * strip i k ≤ b ∧ b < 208 * (i % 2) + 32 * strip i k + 32) : Acc G runs nm u a b (2*i+2) e
  | fill {t : Thread ℓ} {i k q n x : Nat} {e : E} {y : Access Loc E .unit} (at_ : fills[q]? = some n) (work : Work G runs nm t i k n x (.tcCp true) e y)
      (home : u / 2 = pair t) (unit : x = 4 * (u % 2) + a / 32) (col : 464 + 4 * q ≤ b ∧ b < 464 + 4 * q + 4)
      (whole : Covers (G.fp e) u fun a' b => a' / 32 = a / 32 ∧ 464 + 4 * q ≤ b ∧ b < 464 + 4 * q + 4)
      (op : ∃ w, y.op = .copy w ∧ G.Reads w) : Acc G runs nm u a b (2*(i * steps ℓ + k)+1) e
  | use {t : Thread ℓ} {i k j n q : Nat} {e : E} {y : Access Loc E .unit} (at_ : sums[j]? = some n) (work : Work G runs nm t i k n q (sumOp i j) e y)
      (home : u / 2 = pair t) (col : 464 + 4 * j ≤ b ∧ b < 464 + 4 * j + 4 ∨ 480 + 8 * j ≤ b ∧ b < 480 + 8 * j + 8)
      (op : ∃ w, y.op = .read .weak (.feed .tmem) w) : Acc G runs nm u a b (2*(i * steps ℓ + k)+2) e

/-- An issue of a record that issues one thing `n` times. -/
theorem replicate_at {A : Type} {x : A} {n q : Nat} (h : q < n) : (([List.replicate n x] : List (List A))[0]?).bind (·[q]?) = some x := by
  change (List.replicate n x)[q]? = _
  rw [List.getElem?_replicate,ite_eq_left h]


include h in
theorem cell_line {z : Access Loc Nat .unit} (d : Did runs t p m r)
    (hit : (r.unit[i]?).bind (·[j]?) = some z) (mv : moves z.op) (mem : Loc.cell u a b ∈ z.fp) :
    p.pc ∈ feeds ∨ p.pc = 734 := by
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp (id hit)
  have list := List.mem_of_getElem? hu
  rcases d.unit_line h list with pay|work|out|load
  · have ship := d.ship h pay hit mv
    obtain ⟨_,_,N,_,dp⟩ := ship_step d.made ship
    rw [dp] at d
    cases d.inbound h ship hit mv mem with
    | input _ _ _ loc => obtain ⟨_,_,_,_,bad⟩ := KLaunch.allocLoc_heap loc; cases bad
  · exact .inl work
  · obtain ⟨s,v,run⟩ := d.took
    unfold callAt call at run
    simp only [out,show ¬830 < 189 by decide,show ¬830 < 378 by decide,show ¬830 < 643 by decide,ite_false] at run
    rcases store_local h (Nat.mod_lt _ (by decide)) run us list z (List.mem_of_getElem? hb) mem with
      ⟨_,_,bad,_⟩|⟨_,bad,_⟩ <;> cases bad
  exact .inr load

include adm h hr hx ad key in
theorem cover (at_ : G.In e (.cell u a b)) (use : CellUse G e) : a < 128 ∧ ∃ n, Acc G runs nm u a b n e := by
  obtain ⟨g,y,ev,mv⟩ := use
  obtain ⟨t,p,m,r,q,j,x,did,_,hit,iss,eq⟩ := unit_call adm h hr hx ad key ev at_
  obtain ⟨us,hu,hx⟩ := Option.bind_eq_some_iff.mp (id hit)
  obtain ⟨fpe,ope⟩ := Access.mk.inj eq
  have hm : Loc.cell u a b ∈ x.fp := by simpa [Exec.In,Exec.fp,ev,fpe] using at_
  have mv' : moves x.op := by rw [← moves_mapR (Name.unit t m q : Nat → Name (Thread ℓ) Loc),← ope,moves_mapR]; exact mv
  have line := cell_line h did hit mv' hm
  have row := did.row
  have five (n : Nat) : n % 5 < 5 := Nat.mod_lt _ (by decide)
  obtain ⟨s,z,run⟩ := did.took
  have ownEv {op : AsyncOp} (here : (r.own[0]?).bind (·[q]?) = some (.issue op)) :
      G.ev g = .own t (t,m) 0 (.issue op) :=
    Prog.ev_own key iss (by rw [ownAt,row];exact here)
  rcases line with line | line
  · obtain ⟨lead,hi,hk,place⟩ := (feeds_iff line).mp did.made
    rcases List.mem_append.mp (show p.pc ∈ fills ++ sums from line) with line | line
    · obtain ⟨c,hc⟩ := List.mem_iff_getElem?.mp line
      have few : c < 12 := (List.getElem?_eq_some_iff.mp hc).1
      rw [place] at did run
      rw [fill_call hc] at run
      obtain ⟨own,_,each⟩ := h.copies_units few run
      obtain ⟨src,val,dst,rfl,out,cells⟩ := each q us hu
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
      have nw : nm w = .unit t m q 0 := by simpa [Op.mapR] using ope
      obtain ⟨g',y',ev',_,eq'⟩ := Prog.unit_ev key nw row
        (b0 := ⟨src,.read .weak (.feed .src) val⟩) (by rw [hu];rfl)
      have op' := (Access.mk.inj eq').2
      refine ⟨low,_,.fill hc ⟨lead,hk,m,r,g,did,iss,ownEv ?_,ev⟩ (by omega) (by omega) hb ?_ ⟨w,op,?_⟩⟩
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
      have work : Work G runs nm t p.i p.k p.pc q (sumOp p.i c) e y := ⟨lead,hk,m,r,g,did,iss,ownEv (by rw [own]; exact replicate_at q2),ev⟩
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
    obtain ⟨own,one,each⟩ := strip_units col lane run
    obtain ⟨w,b',rfl,lo,hi⟩ := each us (List.mem_of_getElem? hu) x (List.mem_of_getElem? hx)
    cases List.mem_singleton.mp hm
    obtain rfl : q = 0 := by have := (List.getElem?_eq_some_iff.mp hu).1; omega
    obtain ⟨fp',op'⟩ := y
    dsimp only at fpe ope
    subst fpe
    cases op_read ope
    exact ⟨lane,_,.load low rfl did hk (ownEv (by rw [own]; rfl)) ev ⟨lo,hi⟩⟩

end Lachesis.GemmFp4.Cells
