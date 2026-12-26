import Kernels.GemmFp4.Claim
import Kernels.GemmFp4.ElementsTile

/-! # Global output bytes and their last writers -/
namespace Lachesis.GemmFp4.Elements
open Front Static Warp Stage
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
  {y : E}
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b : Nat} {p p' : Spot}
  {e f g g' x w : E} {o o' : AsyncOp} {V c r : Nat} {ls ld : List Loc}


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
    ite_eq_left (by omega)]
  rw [show ((x : Int) + ↑(8*q + r/2)).toNat = x + (8*q + r/2) by omega,show ((y : Int) + ↑j).toNat = y + j by omega]
  simp only [Nat.add_assoc]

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

/-- What a copy's box lists, at its strip's corner. -/
theorem _root_.Lachesis.GemmFp4.Stage.Taken.box (h : Contract ℓ text.program) (C : Stage.Taken G runs nm t V m g x y ls ld) : ∃ ps,
    (output (tensor ℓ text.program 10) (M ℓ) (N ℓ)).bytes [((corner ℓ t V).1 : Int),((corner ℓ t V).2 : Int)] (place (rank t) (stagedAt (V % 4))) = some ps ∧
      ls = (ps.filterMap fun p => p.1.map fun _ => p.2).map (fun a => octet t.1 (a - place (rank t) 0)) ∧ (ps.filterMap (·.1)).mapM (ℓ.allocLoc 1) = some ld := by
  have small := corner_small h t V
  have := C.from'
  rwa [toInt_small small.1,toInt_small small.2.2] at this

/-- **One byte of a strip's copy**: where it is read and where it is written. -/
theorem copy_place (h : Contract ℓ text.program) (C : Stage.Taken G runs nm t V m g x y ls ld) (hc : c < 4) (hj : j < 128) (hr : r < 16) (col : (corner ℓ t V).1 + 8*c + r/2 < N ℓ)
    (row : (corner ℓ t V).2 + j < M ℓ) : ∃ (n : Nat) (l : Loc), ls[n]? = some (octet t.1 (rowAt V j c + r)) ∧ ld[n]? = some l ∧
      ℓ.allocLoc 1 (element ℓ ((corner ℓ t V).1 + 8*c + r/2) ((corner ℓ t V).2 + j) (r%2)) = some l := by
  obtain ⟨ps,hps,rfl,hld⟩ := C.box h
  have mem := box_pair hps (by unfold place stagedAt; omega) hc hj hr col row
  obtain ⟨n,l,h₁,h₂,h₃⟩ := box_place (f := fun a => octet t.1 (a - place (rank t) 0)) hld mem
  refine ⟨n,l,h₁.trans (congrArg some (octet_inj.mpr ⟨rfl,?_⟩)),h₃,h₂⟩
  unfold place rowAt; omega

/-! ## The last write -/

include inj in
/-- A strip's copy by a lane is one. -/
theorem one_copy {m' : Nat} {g' x' y' : E} {ls' ld' : List Loc} (C : Stage.Taken G runs nm t V m g x y ls ld) (C' : Stage.Taken G runs nm t V m' g' x' y' ls' ld') : y = y' := by
  obtain ⟨_,D⟩ := C.did
  obtain ⟨_,D'⟩ := C'.did
  obtain ⟨rfl,_⟩ := D.same D'
  exact inj (C.names.2.2.trans C'.names.2.2.symm)

/-- Of finitely many events the relation `co` has a last. -/
theorem last_of {f : Fin 32 → E} (irrefl : ∀ a, ¬G.co (f a) (f a)) (trans : ∀ a b c, G.co (f a) (f b) → G.co (f b) (f c) → G.co (f a) (f c)) :
    ∃ a, ∀ b, ¬G.co (f a) (f b) := by
  let R : Fin 32 → Fin 32 → Prop := fun a b => G.co (f b) (f a)
  have : Std.Irrefl R := ⟨irrefl⟩
  have : IsTrans (Fin 32) R := ⟨fun a b c p q => trans _ _ _ q p⟩
  obtain ⟨a,_,ha⟩ := (Finite.wellFounded_of_trans_of_irrefl R).has_min Set.univ ⟨0,trivial⟩
  exact ⟨a,fun b h => ha b trivial h⟩

include adm h hr hx ad key inj total
/-- **Each stored byte is copied to its element of the output and stays there**, in a run that ends. -/
theorem shipped (done : Finishes ℓ runs) (K : Stage.Kept G runs nm s V c i n w) (hj : j < 4)
    (col : (corner ℓ s V).1 + 8*c + (4*i+j)/2 < N ℓ) (row : (corner ℓ s V).2 + s.2.val < M ℓ) : ∃ l l' y,
      ℓ.allocLoc 1 (element ℓ ((corner ℓ s V).1 + 8*c + (4*i+j)/2) ((corner ℓ s V).2 + s.2.val) (j%2)) = some l ∧ (G.fp w)[j]? = some l' ∧
      Copies G (w,l') (y,l) ∧ G.Writes y ∧ ∀ y', G.In y' l → ¬G.co y y' := by
  have lane := low_warp h K.low
  have word := K.word
  obtain ⟨_,_,_,_,hc,_⟩ := K.place
  -- the copies of the strip, one for each lane of warp 0
  let u (a : Fin 32) : Thread ℓ := (s.1,⟨a.val,by rw [h.threads]; omega⟩)
  have copy (a : Fin 32) : ∃ m g x y ls ld, Stage.Taken G runs nm (u a) V m g x y ls ld := by
    have zero : kind (u a) = 0 := by
      have : (u a).2.val / 32 = 0 := Nat.div_eq_of_lt a.isLt
      unfold kind; rw [this]; rfl
    obtain ⟨c,mem,op,e⟩ := (made_out (t := u a) (win := wins ℓ (u a)) (p := strips V 830) (by decide : (830 : Nat) ∈ outLines)).mpr ⟨V,K.inside,rfl,by omega,fun _ => zero⟩
    obtain ⟨m,r,D⟩ := did adm h hr hx ad done (p := c.spot) ⟨c,mem,op,rfl⟩
    obtain ⟨g,x,y,ls,ld,_,C,_⟩ := taken_of h key inj total (e ▸ D)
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
    obtain ⟨_,_,_,_,K',_⟩ := (C a).source adm h hr hx ad key inj total rf
    rwa [K'.one inj h K (ad.wf.rf_wf _ _ _ rf).2.2.1 (List.mem_of_getElem? fpw)] at rf
  · obtain ⟨z,ex⟩ := (C a).read
    rw [Exec.fp,ex]; exact read a
  · rw [Exec.fp,(C a).write]; exact write a
  · have wy' := (ad.wf.co_wf _ _ co).2.1
    by_cases init : G.IsInit y'
    · exact ad.wf.co_irrefl _ (ad.wf.co_trans _ _ _ co (ad.wf.co_init _ _ init (wy a) ⟨_,iny',iny a⟩ (by rintro rfl; exact ny a init)) ⟨_,iny a,iny a⟩)
    obtain ⟨_,_,_,_,heap⟩ := KLaunch.allocLoc_heap loc
    rw [heap] at iny'
    rcases heap_access adm h hr hx ad key inj total iny' (.inr wy') init with ⟨t',V',m',g',x',ls',ld',C'⟩ | ⟨bad,_⟩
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
    rw [one_copy inj C' (C _)] at co
    exact last _ co


end Lachesis.GemmFp4.Elements
