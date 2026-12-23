import Proofs.Snapshot.Fp4Gemm.RingPlaces
import Proofs.Snapshot.Fp4Gemm.RingOrders
import Proofs.Snapshot.Fp4Gemm.LedgerCalls
import Proofs.Snapshot.Shared.Project.Issue
import Proofs.Snapshot.Fp8Gemm.Source

/-! # The events at the input ring's bytes

Each is a byte write of a load (`Fill`) or a read of the matrix unit (`Used`), of a step whose stage holds the byte
(`array_access`, `ring_access`). A load that was made has a write at every byte of its buffer (`Did.covers`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t : Thread ℓ}
  {p : Spot} {N q u o m k j : Nat} {r : StepOut Loc} {x i s : E} {l : Loc}

local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- **The record of a load**: it reads bytes of an input and fills its buffer in the pair's other CTA, each place with the byte that its
box says (`brought`), which its unit reads at the same place of its list, or with a zero past the tensor's end. -/
theorem Did.loads (D : Did T t (inStep ℓ N q) m r) (hq : q ∈ ships) : ∃ ls ld lf n y w,
    r = tileRec ls ld (bytes (2 * pair t) (full' (N % 5)) 8) lf n y w ∧ (∀ l ∈ ls, ∃ n, Stage.Input ℓ n ∧ ℓ.allocLoc 1 n = some l) ∧
      (∀ l, l ∈ ld ++ lf ↔ ∃ j < (slab (N % 5) q).2, l = octet (other t) ((slab (N % 5) q).1 + j)) ∧
      (∀ (p : Nat) l, ld[p]? = some l → ∃ j < (slab (N % 5) q).2, ∃ g l', l = octet (other t) ((slab (N % 5) q).1 + j) ∧
        brought ℓ (pair t) (1 - rank t) N q j = some g ∧ ℓ.allocLoc 1 g = some l' ∧ ls[p]? = some l') ∧
      ∀ l ∈ lf, ∃ j < (slab (N % 5) q).2, l = octet (other t) ((slab (N % 5) q).1 + j) ∧ brought ℓ (pair t) (1 - rank t) N q j = none := by
  obtain ⟨a,tile,map,call,placed,box⟩ := load_lays (t := t) (N := N) (y := data ((v.run t).st m)) T.host hq
  have run := D.took
  rw [call] at run
  obtain ⟨ls,ld,lf,n,y,w,e,reads,rest⟩ := T.host.fills_box (Nat.mod_lt _ (by decide)) (by unfold slab; split <;> dsimp only [bufA,bufB,bufSA,bufSB] <;> omega) placed box run
  exact ⟨ls,ld,lf,n,y,w,e,fun l hl => have ⟨_,_,f,a⟩ := reads l hl; ⟨_,brought_input f,a⟩,rest⟩

/-- The record of a copy of factors or a multiply. -/
theorem Did.feeds (D : Did T t (inStep ℓ N q) m r) (hq : q ∈ feeds) : Fed t (N % 5) r := by
  have run := D.took
  rcases List.mem_append.mp hq with hq | hq <;> obtain ⟨c,hc⟩ := List.mem_iff_getElem?.mp hq <;> have few := (List.getElem?_eq_some_iff.mp hc).1
  · rw [inStep,fill_call hc,Nat.div_add_mod'] at run
    exact T.host.factor_fed few run
  · have few : c < 4 := few
    rw [inStep,sum_call hc,Nat.div_add_mod'] at run
    exact T.host.multiply_fed (Nat.mod_lt _ (by decide)) few (show 464 + 4 * c + 4 ≤ 512 by omega) (show 480 + 8 * c + 8 ≤ 512 by omega) run

/-! ## Events -/

theorem octet_home (v : View ℓ runs G) (u o : Nat) : G.space (octet u o) = .shared ∧ G.home (octet u o) = u := by
  obtain ⟨_,_,_,_,_,_,_,sp,home,_⟩ := v.index.part.events
  rw [sp,home]; exact ⟨rfl,rfl⟩

/-- Write `x` of the load that thread `t` made at line `q` of step `N`, for bytes of CTA `u`: issued by `i`, told by the signal `s`. -/
structure Fill (T : Tale v (fun t => (runs t).length) wins) (t : Thread ℓ) (N q m : Nat) (x i s : E) : Prop where
  did : ∃ r, Did T t (inStep ℓ N q) m r
  ship : q ∈ ships
  name : v.name s = .unit t m 0 2
  signal : ∃ tx y, G.ev s = .unit i (.signal (bytes (2 * pair t) (full' (N % 5)) 8) (.mb 0 tx) y)
  issued : v.name i = .own t m 0 0
  issue : G.ev i = .own t (t,m) 0 (.issue .bulkMb)
  unit : G.issueOf x = some i
  access : SharedAccess G (other t) x
  writes : G.Writes x ∧ ¬G.Reads x ∧ G.wv x ≠ .leftover
  span : ∀ l, G.In x l → ∃ j < (slab (N % 5) q).2, l = octet (other t) ((slab (N % 5) q).1 + j)

/-- Read `x` of the operation that thread `t` made at line `q` of step `N`, for byte `o` of CTA `u` of its pair. -/
structure Used (T : Tale v (fun t => (runs t).length) wins) (t : Thread ℓ) (N q m u o : Nat) (x i : E) : Prop where
  did : ∃ r, Did T t (inStep ℓ N q) m r
  feed : q ∈ feeds
  issue : ∃ op : AsyncOp, op.committed ∧ G.ev i = .own t (t,m) 0 (.issue op)
  unit : G.issueOf x = some i
  access : SharedAccess G u x
  reads : ¬G.Writes x
  near : u / 2 = pair t ∧ u < 2 * crowd ℓ
  span : Spans (N % 5) o 1

theorem source_value (ad : G.Admitted) (x : E) : G.rv x ≠ .leftover := by
  by_cases rd : G.Reads x
  · exact ad.rv_ne_leftover rd
  unfold Exec.rv
  cases hx : G.acc? x with
  | none => simp
  | some q => obtain ⟨p,op⟩ := q; cases op <;> simp_all [Exec.Reads,Op.reads,Op.rv?]

/-- What a load does past the mbarriers is a write of its buffer. -/
theorem filled_of (W : Whole T) (D : Did T t (inStep ℓ N q) m r) (hq : q ∈ ships) (name : v.name x = .unit t m k j) (far : 104 ≤ o) (at_ : G.In x (octet u o)) :
    ∃ i s, Fill T t N q m x i s := by
  obtain ⟨ls,ld,lf,n,y,w,rfl,read,span,_⟩ := D.loads hq
  obtain ⟨b,i,⟨fp,op⟩,here,ni,ev,rfl,ope⟩ := D.unit name
  dsimp only at ev ope
  have at' : octet u o ∈ b.fp := by simpa [Exec.In,Exec.fp,ev] using at_
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp here
  obtain rfl : k = 0 := by rcases k with _ | k <;> simp [tileRec] at hu ⊢
  obtain ⟨s,i',y',ns,ni',ev',fp',op'⟩ := D.unit_at W (q := 0) (j := 2) (b := .signal (bytes (2 * pair t) (full' (N % 5)) 8) (.mb 0 (-n)) w) rfl
  obtain rfl := v.index.inj (ni.trans ni'.symm)
  obtain rfl := Cells.access_signal fp' op'
  have issue : G.ev i = .own t (t,m) 0 (.issue .bulkMb) := v.index.own ni D.row rfl
  obtain ⟨sub,way⟩ : (∀ l ∈ b.fp, l ∈ ld ++ lf) ∧ (b.op = .copy 0 ∨ b.op = .write .weak 0) := by
    obtain rfl := Option.some.inj hu
    have mem := List.mem_of_getElem? hb
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ite_nil_left] at mem
    rcases mem with (rfl | rfl | rfl) | ⟨_,rfl⟩
    · obtain ⟨_,_,e⟩ := read _ at'; obtain ⟨_,_,_,_,_,e⟩ := allocLoc_byte e; cases e
    · exact ⟨fun _ h => List.mem_append_left _ h,.inl rfl⟩
    · have := (octet_mem.mp at').2; unfold full' at this; omega
    · exact ⟨fun _ h => List.mem_append_right _ h,.inr rfl⟩
  have span' : ∀ l, G.In x l → ∃ j < (slab (N % 5) q).2, l = octet (other t) ((slab (N % 5) q).1 + j) := fun l hl =>
    (span l).mp (sub l (by simpa [Exec.In,Exec.fp,ev] using hl))
  have key : (∃ c, op = .copy c) ∨ op = .write .weak 0 := by
    rcases way with e | e <;> rw [e] at ope
    · exact .inl (Cells.op_copy ope)
    · exact .inr (Cells.op_write ope)
  refine ⟨i,s,⟨_,D⟩,hq,ns,⟨_,_,ev'⟩,ni,issue,by rw [Exec.issueOf,ev],?_,?_,span'⟩
  · refine shared_access issue rfl ev ?_ at_ (fun l hl => ?_) ?_
    · rcases key with ⟨c,rfl⟩ | rfl <;> rfl
    · obtain ⟨j,_,rfl⟩ := span' l (by simpa [Exec.In,Exec.fp,ev] using hl); exact octet_home v _ _
    · rcases key with ⟨c,rfl⟩ | rfl <;> simp [Op.operand?]
  · rcases key with ⟨c,rfl⟩ | rfl
    · refine ⟨by simp [Exec.Writes,Exec.acc?,ev,Op.writes],by simp [Exec.Reads,Exec.acc?,ev,Op.reads],?_⟩
      rw [show G.wv x = G.rv c by simp [Exec.wv,Exec.acc?,ev]]; exact source_value v.admitted c
    · exact ⟨by simp [Exec.Writes,Exec.acc?,ev,Op.writes],by simp [Exec.Reads,Exec.acc?,ev,Op.reads],by simp [Exec.wv,Exec.acc?,ev]⟩

/-- **A load writes every byte of its buffer.** -/
theorem Did.covers (W : Whole T) (D : Did T t (inStep ℓ N q) m r) (hq : q ∈ ships) (hj : j < (slab (N % 5) q).2) :
    ∃ x i s, Fill T t N q m x i s ∧ G.In x (octet (other t) ((slab (N % 5) q).1 + j)) := by
  obtain ⟨ls,ld,lf,n,y,w,shape,_,span,_⟩ := D.loads hq
  have far := ((slab_spans hj).inside (Nat.mod_lt _ (by decide))).1
  have make {k : Nat} {b : Access Loc Nat .unit} (here : (r.unit[0]?).bind (·[k]?) = some b) (hl : octet (other t) ((slab (N % 5) q).1 + j) ∈ b.fp) :
      ∃ x i s, Fill T t N q m x i s ∧ G.In x (octet (other t) ((slab (N % 5) q).1 + j)) := by
    obtain ⟨x,_,_,nx,_,ev,fp,_⟩ := D.unit_at W here
    have at_ : G.In x (octet (other t) ((slab (N % 5) q).1 + j)) := by rw [Exec.In,Exec.fp,ev]; dsimp only; rw [fp]; exact hl
    obtain ⟨i,s,F⟩ := filled_of W D hq nx (by omega) at_
    exact ⟨x,i,s,F,at_⟩
  rcases List.mem_append.mp ((span _).mpr ⟨j,hj,rfl⟩) with hl | hl
  · exact make (k := 1) (b := ⟨ld,.copy 0⟩) (by rw [shape]; rfl) hl
  · have : lf.isEmpty = false := by cases lf <;> [cases hl; rfl]
    exact make (k := 3) (b := ⟨lf,.write .weak 0⟩) (by rw [shape]; simp [tileRec,this]) hl

/-- **An access of the array past the mbarriers, but its initial value,** is a load's write, a read of the matrix unit, or by a thread of
the array's own CTA: at the word that holds Tensor Memory's address, or in the staging ring. -/
theorem array_access (W : Whole T) (far : 104 ≤ o) (at_ : G.In x (octet u o)) (mem : G.IsMemOp x) (real : ¬G.IsInit x) :
    (∃ t N q m i s, Fill T t N q m x i s ∧ N < turns ℓ (pair t) * steps ℓ ∧ kind t = 5 ∧ wins t) ∨
      (∃ t N q m i, Used T t N q m u o x i ∧ N < turns ℓ (pair t) * steps ℓ ∧ kind t = 4 ∧ rank t = 0 ∧ wins t) ∨
        ∃ t m p r, (v.name x).record = some (t,m) ∧ Did T t p m r ∧ t.1.val = u ∧
          (p.pc ∈ [379,643,645] ∧ o < 108 ∨ (p.pc ∈ Stage.rows ∨ p.pc = 830) ∧ 1024 ≤ o ∧ o < 33792) := by
  have h := T.host
  obtain ⟨t,m,⟨a,b,c,d,q⟩,r,D,pos,st⟩ := place_at T mem real at_
  have row (line : q ∈ Stage.rows) : t.2.val < 128 :=
    have ⟨_,_,_,low,_⟩ := (Stage.made_out (p := ⟨a,b,c,d,q⟩) (List.mem_append_left _ line)).mp D.made; Stage.low_warp h low
  obtain ⟨_,hit⟩ := st.touch
  by_cases line : q ∈ ships ∨ q ∈ feeds
  swap
  · obtain ⟨here,what⟩ := (h.reaches far row hit D.took).resolve_left line
    exact .inr (.inr ⟨t,m,_,_,pos,D,here.symm,what⟩)
  obtain ⟨N,lt,e,who⟩ := (made_ring h (p := ⟨a,b,c,d,q⟩) (by rcases line with line | line <;> simp only [ringLines,List.mem_cons,List.mem_append] <;> tauto)).mp D.made
  dsimp only at e who
  rw [e] at D
  have apart : (q ∈ ships → q ∉ feeds) ∧ q ≠ 238 ∧ q ≠ 611 ∧ q ∉ [464,465,466,467] :=
    (by decide : ∀ q ∈ ships ++ feeds, (q ∈ ships → q ∉ feeds) ∧ q ≠ 238 ∧ q ≠ 611 ∧ q ∉ [464,465,466,467]) _ (List.mem_append.mpr line)
  rcases line with line | line
  · left
    cases st with
    | @own k j _ _ _ hx =>
      obtain ⟨ls,ld,lf,n,y,w,rfl,_⟩ := D.loads line
      rcases k with _ | k <;> rcases j with _ | j <;> simp [tileRec] at hx
    | unit n =>
      obtain ⟨i,s,F⟩ := filled_of W D line n far at_
      exact ⟨_,_,_,_,_,_,F,lt,by tauto⟩
  · right; left
    have F := D.feeds line
    obtain ⟨op,com,own⟩ := F.own
    cases st with
    | @own k j _ _ _ hx =>
      obtain ⟨_,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
      have := List.mem_of_getElem? hs; rw [own,List.mem_singleton] at this; subst this
      obtain ⟨_,_,bad⟩ := List.mem_map.mp (List.mem_of_getElem? hj); cases bad
    | @unit k j b i y n hb ev ni eq hl =>
      obtain ⟨us,hu,hj⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨⟨val,rd⟩,z,hz,span⟩ := F.unit us (List.mem_of_getElem? hu) b (List.mem_of_getElem? hj) u o hl
      obtain ⟨fp,ope⟩ := Access.mk.inj eq
      have issue : G.ev i = .own t (t,m) 0 (.issue op) := v.index.own ni D.row (by rw [own]; change (List.map _ _)[k]? = _; rw [List.getElem?_map,hu]; rfl)
      obtain ⟨o',at',eq⟩ := span _ hl
      obtain ⟨rfl,rfl⟩ := octet_inj.mp eq
      rw [rd] at ope
      have op' := Cells.op_read ope
      refine ⟨t,N,q,m,i,⟨⟨_,D⟩,line,⟨op,com,issue⟩,by rw [Exec.issueOf,ev],?_,?_,by have := h.pair_lt t; omega,at'⟩,lt,by tauto⟩
      · refine shared_access issue (by cases op <;> first | rfl | cases com) ev (by rw [op']; rfl) at_ (fun l hl' => ?_) (by rw [op']; simp [Op.operand?])
        obtain ⟨o',_,rfl⟩ := span l (fp ▸ hl'); exact octet_home v _ _
      · rw [Exec.Writes,Exec.acc?,ev]; dsimp only; rw [op']; simp [Op.writes]

/-- **Every access of a byte of the ring, but its initial value, is a load's write or a read of the matrix unit.** -/
theorem ring_access (W : Whole T) (far : 33792 ≤ o) (at_ : G.In x (octet u o)) (mem : G.IsMemOp x) (real : ¬G.IsInit x) :
    (∃ t N q m i s, Fill T t N q m x i s ∧ N < turns ℓ (pair t) * steps ℓ ∧ kind t = 5 ∧ wins t) ∨
      ∃ t N q m i, Used T t N q m u o x i ∧ N < turns ℓ (pair t) * steps ℓ ∧ kind t = 4 ∧ rank t = 0 ∧ wins t := by
  rcases array_access W (by omega) at_ mem real with F | U | ⟨_,_,_,_,_,_,_,no⟩
  · exact .inl F
  · exact .inr U
  · omega

end Lachesis.Fp4
