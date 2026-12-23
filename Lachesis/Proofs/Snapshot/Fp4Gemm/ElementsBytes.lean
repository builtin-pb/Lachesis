import Proofs.Snapshot.Fp4Gemm.ElementsTile
import Proofs.Snapshot.Fp4Gemm.OutputMemory
import Proofs.Snapshot.Fp4Gemm.Objects
import Proofs.Snapshot.Fp4Gemm.Target

/-! # The output's bytes

A byte that a lane stored in a strip goes to its element of the output, since every copy of the strip reads it from that store
(`Taken.source`). The 32 copies of a strip race, all with the same numbers; the coherence-last of them is the byte's last write
(`shipped`), since nothing else writes the output. -/
namespace Lachesis.Fp4.Elements
open Front Static Project Warp Stage
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {s t : Thread ℓ} {V m n c i j r : Nat}
  {x y g w : E} {l : Loc} {ls ld : List Loc}

/-! ## The box of a strip -/

/-- The byte of the output that a strip's box from element `x` of row `y` takes from place `j`. -/
def outputAt (b M N x y j : Nat) : Option Nat :=
  let i := swizzled 4 j
  if x + i % 64 / 2 < N ∧ y + i / 64 < M then some (b + (2 * (x + i % 64 / 2 + (y + i / 64) * N) + i % 2)) else none

theorem output_at {b M N x y j : Nat} (hj : j < 8192) : boxByte (output b M N) 2 4 [(x : Int),(y : Int)] j = outputAt b M N x y j := by
  have lt := swizzled_lt (w := 4) (total := 8192) (by decide) (by decide) (by decide) hj
  simp only [boxByte,outputAt,output,taken,digits,List.modifyHead_cons,List.zip_cons_cons,List.zip_nil_right,List.map_cons,List.map_nil,List.all_cons,List.all_nil,
    List.sum_cons,List.sum_nil,Nat.div_one,Nat.mul_one,Nat.reduceAdd,Nat.reduceSub,Nat.cast_one,Int.ediv_one]
  generalize swizzled 4 j = i at lt ⊢
  refine ite_map (by simp; omega) fun h => ?_
  rw [show ((x : Int) + ((i / 2 % 32 : Nat) : Int)).toNat = x + i % 64 / 2 by omega,show ((y : Int) + ((i / 2 / 32 % 128 : Nat) : Int)).toNat = y + i / 64 by omega]
  ring

/-- **The box ships an element inside the output**: byte `r` of the `q`-th 16 of row `j`, from its swizzled place in the strip. -/
theorem box_pair {b M N sh x y q : Nat} {ps : List (Option Nat × Nat)} (h : (output b M N).bytes [(x : Int),(y : Int)] sh = some ps) (al : sh % 512 = 0)
    (hq : q < 4) (hj : j < 128) (hr : r < 16) (inx : x + 8*q + r/2 < N) (iny : y + j < M) :
    (some (b + (2*(x + 8*q + r/2 + (y+j)*N) + r%2)),sh + 64*j + 16*(q ^^^ (j/2%4)) + r) ∈ ps := by
  obtain ⟨i,hi⟩ : ∃ i, i = 64*j + 16*q + r := ⟨_,rfl⟩
  have lt := swizzled_lt (w := 4) (x := i) (total := 8192) (by decide) (by decide) (by decide) (by omega)
  have place : swizzled 4 i = 64*j + 16*(q ^^^ (j/2%4)) + r := by
    have := swizzled_shift (w := 4) (s := 512 * (j/8)) (x := 64*(j%8) + 16*q + r) (by decide) (by decide) (by omega)
    have low : ∀ j < 8, ∀ q < 4, ∀ r < 16, swizzled 4 (64*j + 16*q + r) = 64*j + 16*(q ^^^ (j/2%4)) + r := by decide +kernel
    rw [show i = 512 * (j/8) + (64*(j%8) + 16*q + r) by omega,this,low _ (Nat.mod_lt _ (by decide)) _ hq _ hr,show j%8/2%4 = j/2%4 by omega]
    omega
  refine ((output_lays al).mem h).mpr ⟨_,lt,Prod.ext ?_ (by dsimp only; rw [place]; omega)⟩
  dsimp only
  rw [output_at lt,outputAt,swizzled_twice (by decide) (by decide)]
  dsimp only
  rw [show i % 64 / 2 = 8*q + r/2 by omega,show i / 64 = j by omega,show i % 2 = r % 2 by omega,
    ite_eq_left (by omega),Nat.add_assoc x]

/-- A pair of a copy is one place of what it reads and of what it writes. -/
theorem box_place {ps : List (Option Nat × Nat)} {f : Nat → Loc} {g : Nat → Option Loc} {a b : Nat}
    (hld : (ps.filterMap (·.1)).mapM g = some ld) (mem : (some b,a) ∈ ps) :
    ∃ (n : Nat) (l : Loc), ((ps.filterMap fun p => p.1.map fun _ => p.2).map f)[n]? = some (f a) ∧ g b = some l ∧ ld[n]? = some l := by
  induction ps generalizing ld with
  | nil => simp at mem
  | cons p ps ih =>
    obtain ⟨_|b',a'⟩ := p
    · exact ih (by simpa using hld) (by simpa using mem)
    simp only [List.filterMap_cons,Option.map_some,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hld ⊢
    obtain ⟨l,hl,ls,hls,rfl⟩ := hld
    rcases List.mem_cons.mp mem with e | mem
    · cases e; exact ⟨0,l,rfl,hl,rfl⟩
    · obtain ⟨n,l',h₁,h₂,h₃⟩ := ih hls mem
      exact ⟨n+1,l',h₁,h₂,h₃⟩

/-- **A copy writes each byte once.** -/
theorem box_once {b M N sh x y : Nat} {ps : List (Option Nat × Nat)} (h : (output b M N).bytes [(x : Int),(y : Int)] sh = some ps) (al : sh % 512 = 0) :
    (ps.filterMap (·.1)).Nodup := by
  rw [((((output_lays al).congr fun _ => output_at) _ h).filterMap _).nodup_iff,List.filterMap_map]
  refine List.nodup_range.filterMap fun j j' u hj hj' => ?_
  simp only [Function.comp,outputAt,Option.mem_def,Option.ite_none_right_eq_some,Option.some.injEq] at hj hj'
  obtain ⟨⟨a,-⟩,e⟩ := hj
  obtain ⟨⟨a',-⟩,e'⟩ := hj'
  suffices swizzled 4 j = swizzled 4 j' by rw [← swizzled_twice (w := 4) (x := j) (by decide) (by decide),this,swizzled_twice (by decide) (by decide)]
  generalize swizzled 4 j = i at *; generalize swizzled 4 j' = i' at *
  have pos : 0 < N := by omega
  have eq : x + i % 64 / 2 + (y + i / 64) * N = x + i' % 64 / 2 + (y + i' / 64) * N := by omega
  have row := congrArg (· / N) eq
  simp only [Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt a,Nat.div_eq_of_lt a'] at row
  rw [show y + i / 64 = y + i' / 64 by omega] at eq
  omega

/-- What a copy's box lists, at its strip's corner. -/
theorem _root_.Lachesis.Fp4.Stage.Taken.box (h : Host ℓ) (C : Taken T t V m g x y ls ld) : ∃ ps,
    (output (tensor ℓ program 10) (M ℓ) (N ℓ)).bytes [((corner ℓ t V).1 : Int),((corner ℓ t V).2 : Int)] (place (rank t) (stagedAt (V % 4))) = some ps ∧
      ls = (ps.filterMap fun p => p.1.map fun _ => p.2).map (fun a => octet t.1 (a - place (rank t) 0)) ∧ (ps.filterMap (·.1)).mapM (ℓ.allocLoc 1) = some ld := by
  have small := corner_small h t V
  have := C.from'
  rwa [toInt_small small.1,toInt_small small.2.2] at this

/-- **One byte of a strip's copy**: where it is read and where it is written. -/
theorem copy_place (h : Host ℓ) (C : Taken T t V m g x y ls ld) (hc : c < 4) (hj : j < 128) (hr : r < 16) (col : (corner ℓ t V).1 + 8*c + r/2 < N ℓ)
    (row : (corner ℓ t V).2 + j < M ℓ) : ∃ (n : Nat) (l : Loc), ls[n]? = some (octet t.1 (rowAt V j c + r)) ∧ ld[n]? = some l ∧
      ℓ.allocLoc 1 (element ℓ ((corner ℓ t V).1 + 8*c + r/2) ((corner ℓ t V).2 + j) (r%2)) = some l := by
  obtain ⟨ps,hps,rfl,hld⟩ := C.box h
  have mem := box_pair hps (by unfold place stagedAt; omega) hc hj hr col row
  obtain ⟨n,l,h₁,h₂,h₃⟩ := box_place (f := fun a => octet t.1 (a - place (rank t) 0)) hld mem
  refine ⟨n,l,h₁.trans (congrArg some (octet_inj.mpr ⟨rfl,?_⟩)),h₃,h₂⟩
  unfold place rowAt; omega

/-! ## The last write -/

/-- A strip's copy by a lane is one. -/
theorem one_copy {m' : Nat} {g' x' y' : E} {ls' ld' : List Loc} (C : Taken T t V m g x y ls ld) (C' : Taken T t V m' g' x' y' ls' ld') : y = y' := by
  obtain ⟨_,D⟩ := C.did
  obtain ⟨_,D'⟩ := C'.did
  obtain ⟨rfl,_⟩ := D.same D'
  exact v.index.inj (C.names.2.2.trans C'.names.2.2.symm)

/-- Of finitely many events the relation `co` has a last. -/
theorem last_of {f : Fin 32 → E} (irrefl : ∀ a, ¬G.co (f a) (f a)) (trans : ∀ a b c, G.co (f a) (f b) → G.co (f b) (f c) → G.co (f a) (f c)) :
    ∃ a, ∀ b, ¬G.co (f a) (f b) := by
  let R : Fin 32 → Fin 32 → Prop := fun a b => G.co (f b) (f a)
  have : Std.Irrefl R := ⟨irrefl⟩
  have : IsTrans (Fin 32) R := ⟨fun a b c p q => trans _ _ _ q p⟩
  obtain ⟨a,_,ha⟩ := (Finite.wellFounded_of_trans_of_irrefl R).has_min Set.univ ⟨0,trivial⟩
  exact ⟨a,fun b h => ha b trivial h⟩

/-- **Each stored byte is copied to its element of the output and stays there**, in a run that ends. -/
theorem shipped (W : Whole T) (done : ∀ t, (runs t).length = (tape t (wins t)).length) (K : Stage.Kept T s V c i n w) (hj : j < 4)
    (col : (corner ℓ s V).1 + 8*c + (4*i+j)/2 < N ℓ) (row : (corner ℓ s V).2 + s.2.val < M ℓ) : ∃ l l' y, 
      ℓ.allocLoc 1 (element ℓ ((corner ℓ s V).1 + 8*c + (4*i+j)/2) ((corner ℓ s V).2 + s.2.val) (j%2)) = some l ∧ (G.fp w)[j]? = some l' ∧
      Copies G (w,l') (y,l) ∧ G.Writes y ∧ ∀ y', G.In y' l → ¬G.co y y' := by
  have h := T.host
  have lane := low_warp h K.low
  have word := K.word
  obtain ⟨_,_,_,_,hc,_⟩ := K.place
  obtain ⟨ww,_,_,_,_,_,_,inw⟩ := K.facts
  have ad := v.admitted
  -- the copies of the strip, one for each lane of warp 0
  let u (a : Fin 32) : Thread ℓ := (s.1,⟨a.val,by rw [h.threads]; omega⟩)
  have copy (a : Fin 32) : ∃ m g x y ls ld, Taken T (u a) V m g x y ls ld := by
    have zero : kind (u a) = 0 := by
      have : (u a).2.val / 32 = 0 := Nat.div_eq_of_lt a.isLt
      unfold kind; rw [this]; rfl
    obtain ⟨c,mem,op,e⟩ := (made_out (t := u a) (win := wins (u a)) (p := strips V 830) (by decide : (830 : Nat) ∈ outLines)).mpr ⟨V,K.inside,rfl,by omega,fun _ => zero⟩
    obtain ⟨m,r,D⟩ := all_done T (done (u a)) mem op
    obtain ⟨g,x,y,ls,ld,_,C,_⟩ := taken_of W (e ▸ D)
    exact ⟨m,g,x,y,ls,ld,C⟩
  choose m g x y ls ld C using copy
  have at_ (a : Fin 32) := copy_place h (C a) (j := s.2.val) (r := 4*i+j) hc lane (by omega) col row
  choose p l read write there using at_
  have same (a b : Fin 32) : l a = l b := Option.some.inj ((there a).symm.trans (there b))
  have wy (a : Fin 32) : G.Writes (y a) := by rw [Exec.Writes,Exec.acc?,(C a).write]; rfl
  have ny (a : Fin 32) : ¬G.IsInit (y a) := by rintro ⟨_,_,no⟩; rw [(C a).write] at no; cases no
  have iny (a : Fin 32) : G.In (y a) (l a) := by rw [Exec.In,Exec.fp,(C a).write]; exact List.mem_of_getElem? (write a)
  obtain ⟨a,last⟩ := last_of (G := G) (f := y) (fun a => ad.wf.co_irrefl _) fun a b c p q => ad.wf.co_trans _ _ _ p q ⟨l a,iny a,same a c ▸ iny c⟩
  have loc := there a
  rw [show (4*i+j)%2 = j%2 by omega] at loc
  have fpw : (G.fp w)[j]? = some (octet s.1 (rowAt V s.2.val c + (4*i+j))) := by
    obtain ⟨_,ev⟩ := K.ev
    rw [Exec.fp,ev]
    change (bytes _ _ _)[_]? = _
    rw [bytes,Dynamic.bytes,List.getElem?_map,List.getElem?_range hj,Option.map_some,Nat.add_assoc]
  refine ⟨l a,_,y a,loc,fpw,⟨x a,p a,?_,wy a,?_,?_,.inl ⟨_,_,(C a).write⟩⟩,wy a,fun y' iny' co => ?_⟩
  · -- the copy read this store
    obtain ⟨z,ex⟩ := (C a).read
    have rd : G.Reads (x a) := by rw [Exec.Reads,Exec.acc?,ex]; rfl
    have inx : G.In (x a) (octet s.1 (rowAt V s.2.val c + (4*i+j))) := by rw [Exec.In,Exec.fp,ex]; exact List.mem_of_getElem? (read a)
    obtain ⟨w',rf⟩ := ad.wf.rf_total _ _ rd inx
    obtain ⟨_,_,_,_,K',_⟩ := (C a).source W rf
    rwa [K'.one h K (ad.wf.rf_wf _ _ _ rf).2.2.1 (List.mem_of_getElem? fpw)] at rf
  · obtain ⟨z,ex⟩ := (C a).read
    rw [Exec.fp,ex]; exact read a
  · rw [Exec.fp,(C a).write]; exact write a
  · have wy' := (ad.wf.co_wf _ _ co).2.1
    by_cases init : G.IsInit y'
    · exact ad.wf.co_irrefl _ (ad.wf.co_trans _ _ _ co (ad.wf.co_init _ _ init (wy a) ⟨_,iny',iny a⟩ (by rintro rfl; exact ny a init)) ⟨_,iny a,iny a⟩)
    obtain ⟨_,_,_,_,_,heap⟩ := allocLoc_byte loc
    rw [heap] at iny'
    rcases heap_access W iny' (.inr wy') init with ⟨t',V',m',g',x',ls',ld',C'⟩ | ⟨bad,_⟩
    swap; · exact bad wy'
    obtain ⟨n₁,in₁,e₁⟩ := C'.cells _ (by rwa [Exec.In,Exec.fp,C'.write] at iny')
    obtain ⟨n₂,in₂,e₂⟩ := (C a).cells _ (List.mem_of_getElem? (write a))
    rw [heap] at e₂
    obtain rfl := KLaunch.allocLoc_inj e₁ e₂
    obtain ⟨cta,rfl⟩ := element_one h C'.inside (C a).inside in₁ in₂
    have low : t'.2.val < 32 := by
      have := C'.first; have := t'.2.isLt; have := h.threads
      unfold kind at *; split_ifs at * <;> omega
    have mine : t' = u ⟨t'.2.val,low⟩ := Prod.ext (Fin.ext cta) rfl
    rw [mine] at C'
    rw [one_copy C' (C _)] at co
    exact last _ co

/-- **Every write of global memory is a strip's copy.** -/
theorem global_copy (W : Whole T) (ww : G.Writes w) (ni : ¬G.IsInit w) (inw : G.In w l) (glob : G.space l = .global) :
    ∃ t V m g x ls ld, Taken T t V m g x w ls ld := by
  have sp : (ℓ.prog program).space l = .global := by rw [← v.index.part.events.space]; exact glob
  cases l with
  | heap k o =>
    rcases heap_access W inw (.inr ww) ni with ⟨t,V,m,g,x,ls,ld,C⟩ | ⟨bad,_⟩
    · exact ⟨t,V,m,g,x,ls,ld,C⟩
    · exact (bad ww).elim
  | byte n pl o =>
    exfalso
    obtain ⟨t,m,r,pos,row,hit⟩ := Project.Touch.write v.index.atName ww inw ni
    obtain ⟨p,r',D⟩ := did_of T pos
    obtain rfl := Option.some.inj (D.row.symm.trans row)
    obtain ⟨b,declared,read⟩ := D.names hit
    cases b with
    | true => cases read rfl
    | false => obtain ⟨_,_,rfl⟩ := declared; cases sp
  | _ => cases sp

/-- It is of an element of the output. -/
theorem global_only (W : Whole T) (ww : G.Writes w) (ni : ¬G.IsInit w) (inw : G.In w l) (glob : G.space l = .global) :
    ∃ b < (written ℓ program).2, ℓ.allocLoc 1 ((written ℓ program).1 + b) = some l := by
  obtain ⟨_,_,_,_,_,_,_,C⟩ := global_copy W ww ni inw glob
  obtain ⟨n,within,e⟩ := C.cells _ (by rwa [Exec.In,Exec.fp,C.write] at inw)
  obtain ⟨x,y,b,hb,hx,hy,_,_,_,_,rfl⟩ := within.made
  refine ⟨2*(x+y*N ℓ)+b,?_,e⟩
  have := Nat.mul_le_mul_right (N ℓ) (show y+1 ≤ M ℓ from hy)
  rw [Nat.succ_mul] at this
  change _ < 2 * M ℓ * N ℓ
  rw [Nat.mul_assoc]; omega

end Lachesis.Fp4.Elements
