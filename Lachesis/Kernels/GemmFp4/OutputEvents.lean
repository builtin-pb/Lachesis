import Kernels.GemmFp4.OutputRecords
import Kernels.GemmFp4.RingEvents

/-! # Lane stores and copies of output strips -/
namespace Lachesis.GemmFp4.Stage
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c V V' c' o : Nat} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {j k q q' : Nat} {r r' : StepOut Loc}
  {s t' : Thread ℓ} {x y z : E} {l : Loc} {ls ld : List Loc}
  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)

theorem visit_strip (lt : V < 8 * turns ℓ (pair t)) : visit true t (2*V) = strips V 819 ∧ visit true t (2*V+1) = strips V 834 := by
  unfold visit strips
  rw [ite_eq_left rfl,ite_eq_left (by omega : 2*V < 16 * turns ℓ (pair t)),ite_eq_left rfl,ite_eq_left (by omega : 2*V+1 < 16 * turns ℓ (pair t)),
    show 2*V/16 = V/8 by omega,show 2*V%16/2 = V%8 by omega,show (2*V+1)/16 = V/8 by omega,show (2*V+1)%16/2 = V%8 by omega,
    ite_eq_left (by omega : 2*V%2 = 0),ite_eq_right (by omega : ¬(2*V+1)%2 = 0)]
  exact ⟨rfl,rfl⟩

theorem strips_lt (h : V < V' ∨ V = V' ∧ q < q') : strips V q < strips V' q' := by
  rw [Spot.lt_def]; unfold strips; dsimp only; omega

theorem strips_inj (h : strips V q = strips V' q') : V = V' ∧ q = q' := by
  unfold strips at h; simp only [Spot.mk.injEq,true_and] at h; omega



/-- Store `i` of thread `t`'s `c`-th line in strip `V`. -/
structure Kept (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (runs : Thread ℓ → List (StepOut Loc)) (nm : E → Name (Thread ℓ) Loc) (t : Thread ℓ) (V c i m : Nat) (x : E) : Prop where
  inside : V < 8 * turns ℓ (pair t)
  low : kind t < 4
  word : i < 4
  did : ∃ q r, rows[c]? = some q ∧ Did runs t (strips V q) m r
  name : nm x = .own t m 0 i
  ev : ∃ n : Nat, X.ev x = .own t (t,m) 0 (.acc ⟨bytes t.1 (rowAt V t.2.val c + 4*i) 4,.write .weak n⟩)

/-- The copy of strip `V` by lane `t`: its issue `g`, the read `x` of the staged bytes `ls` and the write `y` of the elements `ld`. -/
structure Taken (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (runs : Thread ℓ → List (StepOut Loc)) (nm : E → Name (Thread ℓ) Loc) (t : Thread ℓ) (V m : Nat) (g x y : E) (ls ld : List Loc) : Prop where
  inside : V < 8 * turns ℓ (pair t)
  first : kind t = 0
  did : ∃ r, Did runs t (strips V 830) m r
  names : nm g = .own t m 0 0 ∧ nm x = .unit t m 0 0 ∧ nm y = .unit t m 0 1
  issue : X.ev g = .own t (t,m) 0 (.issue .bulkGroup)
  read : ∃ z, X.ev x = .unit g ⟨ls,.read .weak (.feed .src) z⟩
  write : X.ev y = .unit g ⟨ld,.copy x⟩
  from' : ∃ ps, (output (tensor ℓ text.program 10) (M ℓ) (N ℓ)).bytes [toInt 32 (corner ℓ t V).1,toInt 32 (corner ℓ t V).2] (place (rank t) (stagedAt (V % 4))) = some ps ∧
    ls = (ps.filterMap fun p => p.1.map fun _ => p.2).map (fun a => octet t.1 (a - place (rank t) 0)) ∧ (ps.filterMap (·.1)).mapM (ℓ.allocLoc 1) = some ld
  stage : ∀ l ∈ ls, ∃ j < 8192, l = octet t.1 (stagedAt (V % 4) + j)
  cells : ∀ l ∈ ld, ∃ n, Within t V n ∧ ℓ.allocLoc 1 n = some l



include named cover
theorem _root_.Lachesis.GemmFp4.Did.unit_at {b : Access Loc Nat .unit} (D : Did runs t p m r)
    (here : (r.unit[q]?).bind (·[j]?) = some b) : ∃ e g y, name e = .unit t m q j ∧ name g = .own t m 0 q ∧ X.ev e = .unit g y ∧ y.fp = b.fp ∧
      y.op.mapR name = b.op.mapR (.unit t m q) := by
  obtain ⟨e,ne⟩ := cover (.unit t m q j) (by rw [Prog.evAt,D.row,Option.bind_some,here];rfl)
  obtain ⟨g,y,ev,ng,eq⟩ := Prog.unit_ev named ne D.row here
  exact ⟨e,g,y,ne,ng,ev,Access.mk.inj eq⟩

theorem _root_.Lachesis.GemmFp4.Did.own {x : Ev Loc} (D : Did runs t p m r)
    (here : (r.own[k]?).bind (·[j]?) = some x) :
    ∃ e, name e = .own t m k j ∧ X.ev e = .own t (t,m) k x := by
  obtain ⟨e,ne⟩ := cover (.own t m k j) (by rw [Prog.evAt,ownAt,D.row,Option.bind_some,here];rfl)
  exact ⟨e,ne,Prog.ev_own named ne (by rw [ownAt,D.row];exact here)⟩

include h inj
theorem taken_of {r : StepOut Loc} (D : Did runs t (strips V 830) m r) : ∃ g x y ls ld z, Taken X runs name t V m g x y ls ld ∧ r = storeRec ls ld z := by
  obtain ⟨V',hV,e,_,first⟩ := (made_out (p := strips V 830) (show (830 : Nat) ∈ outLines by decide)).mp D.made
  obtain rfl := (strips_inj e).1
  obtain ⟨ps,ls,ld,z,hps,hls,hld,rfl,stage,cells⟩ := D.shipped h
  obtain ⟨g,ng,hg⟩ := D.own named cover (k := 0) (j := 0) (x := .issue .bulkGroup) rfl
  obtain ⟨x,g',⟨_,ox⟩,nx,ng',ex,rfl,hx⟩ := D.unit_at named cover (q := 0) (j := 0) rfl
  obtain ⟨y,g'',⟨_,oy⟩,ny,ng'',ey,rfl,hy⟩ := D.unit_at named cover (q := 0) (j := 1) rfl
  obtain rfl := inj (ng'.trans ng.symm)
  obtain rfl := inj (ng''.trans ng'.symm)
  obtain rfl := op_read hx
  obtain ⟨w,rfl⟩ := op_copy hy
  obtain rfl := inj ((Op.copy.inj hy).trans nx.symm)
  exact ⟨_,_,y,_,_,_,⟨hV,first (show (830 : Nat) ∈ shipping by decide),⟨_,D⟩,⟨ng,nx,ny⟩,hg,⟨_,ex⟩,ey,⟨ps,hps,hls,hld⟩,stage,cells⟩,rfl⟩


theorem taken_at (D : Did runs t (strips V 830) m r) (key : name x = .unit t m k j)
    {b : Access Loc Nat .unit} (hit : (r.unit[k]?).bind (·[j]?) = some b) (mem : l ∈ b.fp) :
    ∃ g y ls ld, Taken X runs name t V m g x y ls ld ∧ l ∈ ls ∨ Taken X runs name t V m g y x ls ld ∧ l ∈ ld := by
  obtain ⟨g,x',y,ls,ld,z,K,rfl⟩ := taken_of h named inj cover D
  rcases k with _ | k <;> rcases j with _ | _ | j <;> simp [storeRec] at hit <;> subst b
  · obtain rfl := inj (key.trans K.names.2.1.symm); exact ⟨_,_,_,_,.inl ⟨K,mem⟩⟩
  · obtain rfl := inj (key.trans K.names.2.2.symm); exact ⟨_,_,_,_,.inr ⟨K,mem⟩⟩

include a hr hx ad in
theorem staged (lo : 1024 ≤ o) (hi : o < 33792) (at_ : X.In x (octet u o)) (mem : X.IsMemOp x) (ni : ¬X.IsInit x) :
    (∃ t V c i m, Kept X runs name t V c i m x) ∨ ∃ t V m g y ls ld, Taken X runs name t V m g x y ls ld := by
  cases ev : X.ev x with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | own t row k act =>
    cases act with
    | acc b =>
      obtain ⟨V,c,i,q,m,r,v,D,lt,low,hc,hi,nm,ev,_⟩ := direct_stage a h hr hx ad named ev lo at_
      exact .inl ⟨t,V,c,i,m,lt,low,hi,⟨_,_,hc,D⟩,nm,_,ev⟩
    | _ => simp [IsMemOp,Reads,Writes,acc?,ev] at mem
  | unit g b =>
    obtain ⟨t,p,m,r,i,j,z,d,nm,hit,_,eq,ra⟩ := unit_byte a h hr hx ad named ev at_ (buffer_soft (by omega))
    have here : octet u o ∈ z.fp := by simpa [Exec.In,fp,ev,(Access.mk.inj eq).1] using at_
    have line : p.pc = 830 := by
      cases ra with
      | input _ _ _ loc =>
        obtain ⟨_,_,_,_,eq⟩ := KLaunch.allocLoc_heap loc; cases eq
      | stage keep => exact keep
      | _ => omega
    obtain ⟨V,_,loc,_⟩ := (made_out (by rw [line];decide)).mp d.made
    rw [loc,line] at d
    obtain ⟨g',y,ls,ld,⟨K,_⟩|⟨K,put⟩⟩ := taken_at h named inj cover d nm hit here
    · exact .inr ⟨_,_,_,_,_,_,_,K⟩
    obtain ⟨_,_,loc⟩ := K.cells _ put
    obtain ⟨_,_,_,_,bad⟩ := KLaunch.allocLoc_heap loc; cases bad

end Lachesis.GemmFp4.Stage
