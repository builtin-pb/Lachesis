import Proofs.Snapshot.Fp4Gemm.ObjectsBytes
import Proofs.Snapshot.Fp4Gemm.ValidGauge
import Proofs.Snapshot.Fp4Gemm.Sound

/-! # The words of the machine, the mbarriers and the address of Tensor Memory are settled

`everywhere` splits the locations: the ones settled here (`Object`), Tensor Memory with what administers it, the input ring, the
staging strips and the global allocations. Here belong

* the words of the meetings and barriers, where every access is a step of the word's one object (`settled_word`);
* the mbarriers, one object each from its initialization on (`settled_gauge`), and the word that holds Tensor Memory's address,
  which the allocation stores before barrier 2 and the warps load after it (`settled_address`);
* the parameters, which are only read (`settled_param`), and what no access reaches (`settled_absent`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {e x y : E} {l : Loc} {u o : Nat}

/-- A location that no access reaches. -/
theorem settled_absent (ad : G.Admitted) (none' : ∀ e, G.IsMemOp e → ¬G.IsInit e → ¬G.In e l) : Settled G l := by
  refine ⟨fun ⟨x,_,wr,_,real,_,at_,_⟩ => none' x (.inr wr) real at_,fun rf _ => ?_⟩
  obtain ⟨_,rd,_,at_⟩ := ad.wf.rf_wf _ _ _ rf
  exact (none' _ (.inl rd) (Exec.Reads.not_init rd) at_).elim

/-! ## The machine's words -/

/-- A word of a meeting, a round of the cluster barrier, a named barrier or a warpgroup. -/
def counts : Loc → Bool | .meet .. | .cround .. | .bar .. | .wg .. => true | _ => false

/-- **Every access of such a word is a step of its one object.** -/
theorem word_step (W : Whole T) (is : counts l) (mem : G.IsMemOp e) (real : ¬G.IsInit e) (at_ : G.In e l) : G.obj e = true ∧ G.fp e = [l] := by
  obtain ⟨_,act⟩ := Exec.access_of mem real
  obtain ⟨_,_,_,_,_,_,_,_,_,ev,d⟩ := Valid.does_at T W.total (by cases l <;> first | trivial | cases is) act at_
  rw [(Exec.own_facts ev).2.1,(Exec.own_facts ev).2.2.2.2.1]
  cases l with
  | meet | cround => obtain ⟨fp,⟨_,_,op⟩ | ⟨_,_,_,op⟩⟩ := d <;> exact ⟨by rw [op]; rfl,fp⟩
  | bar => obtain ⟨fp,⟨_,_,_,_,op⟩ | ⟨_,_,_,op⟩⟩ := d <;> exact ⟨by rw [op]; rfl,fp⟩
  | wg => exact d.elim
  | _ => cases is

theorem settled_word (W : Whole T) (is : counts l) : Settled G l := by
  constructor
  · rintro ⟨x,y,wx,my,nx,ny,ax,ay,_,atom,_⟩
    obtain ⟨ox,fx⟩ := word_step W is (.inr wx) nx ax
    obtain ⟨oy,fy⟩ := word_step W is my ny ay
    exact atom (.inr ⟨ox,oy,fun l => by rw [Exec.In,Exec.In,fx,fy]⟩)
  · intro x y rf data
    obtain ⟨_,ry,_,ay⟩ := v.admitted.wf.rf_wf _ _ _ rf
    rw [(word_step W is (.inl ry) (Exec.Reads.not_init ry) ay).1] at data; cases data

/-! ## The mbarriers -/

/-- **An mbarrier's bytes are settled.** -/
theorem settled_gauge (W : Whole T) (low : o < 104) : Settled G (octet u o) := by
  constructor
  · rintro ⟨x,y,wx,my,nx,ny,ax,ay,_,atom,xy,yx,_⟩
    rcases gauge_step W low (.inr wx) nx ax with ⟨no,_,⟨_,_,_,_,ev⟩,begun⟩ | ⟨ox,w,real,fx⟩ <;> rcases gauge_step W low my ny ay with ⟨no',rd,_,begun'⟩ | ⟨oy,w',real',fy⟩
    · obtain rfl := begun.one T begun'
      exact atom (.inl ⟨.inl ⟨_,_,_,_,_,_,_,ev,ev⟩,rfl,fun _ _ => ⟨fun _ => Iff.rfl,rfl⟩⟩)
    · exact xy (begun_before T nx wx no ax oy ay real' fy)
    · exact yx (begun_before T ny (my.resolve_left rd) no' ay ox ax real fx)
    · rw [Exec.In,fx] at ax; rw [Exec.In,fy] at ay
      obtain rfl := Word.apart real real' ax ay
      exact atom (.inr ⟨ox,oy,fun l => by rw [Exec.In,Exec.In,fx,fy]⟩)
  · intro x y rf data
    obtain ⟨_,ry,_,ay⟩ := v.admitted.wf.rf_wf _ _ _ rf
    rcases gauge_step W low (.inl ry) (Exec.Reads.not_init ry) ay with ⟨_,no,_⟩ | ⟨ob,_⟩
    · exact (no ry).elim
    · rw [ob] at data; cases data

/-! ## The address of Tensor Memory -/

/-- Of the array's bytes 104 to 1023 the first four are accessed, by a write or by a load of the address. -/
theorem address_step (W : Whole T) (lo : 104 ≤ o) (hi : o < 1024) (mem : G.IsMemOp e) (real : ¬G.IsInit e) (at_ : G.In e (octet u o)) :
    o < 108 ∧ (G.Writes e ∨ ∃ t m, u = t.1.val ∧ kind t ≠ 5 ∧ (∃ c : Slot, (tape t (wins t))[m]? = some c ∧ c.spot = loads t) ∧ m < (runs t).length ∧
      ¬G.Writes e ∧ ¬G.IsNc e ∧ ∃ k a, G.ev e = .own t (t,m) k (.acc a) ∧ G.tcgen05 e = false) := by
  rcases array_access W lo at_ mem real with ⟨_,_,_,_,_,_,F,_⟩ | ⟨_,N,_,_,_,U,_⟩ | ⟨t,m,p,r,pos,D,rfl,what⟩
  · obtain ⟨j,hj,e⟩ := F.span _ at_
    have := (octet_inj.mp e).2; have := (slab_spans hj).inside (Nat.mod_lt _ (by decide)); omega
  · have := U.span.inside (Nat.mod_lt _ (by decide)); omega
  obtain ⟨line,small⟩ := what.resolve_right (by omega)
  refine ⟨small,or_iff_not_imp_left.mpr fun wr => ?_⟩
  obtain ⟨_,_,_,_,D',pos',st⟩ := place_at T mem real at_
  cases pos.symm.trans pos'
  cases D.row.symm.trans D'.row
  have K := Valid.kinds_of W.total D
  cases st with
  | @own k j a name ev there reach =>
    obtain ⟨_,_,wrs,_⟩ := Exec.own_facts ev
    obtain ⟨_,moves,stores⟩ := ((K.own there).at_ (l := octet t.1.val o) reach).resolve_left fun d => by have : o < 104 := d.1; omega
    have line : p.pc ∈ handles := by
      have : p.pc ≠ 643 := fun e => wr (wrs.mpr (stores e))
      simp only [List.mem_cons,List.not_mem_nil,or_false,handles] at line ⊢; omega
    obtain ⟨c,hc,op,rfl⟩ := D.slot
    have spot := handle_spot (List.mem_of_getElem? hc) line
    refine ⟨t,m,rfl,(loads_at t (wins t)).mp ⟨c,List.mem_of_getElem? hc,spot⟩,⟨c,hc,spot⟩,(List.getElem?_eq_some_iff.mp D.row).1,wr,?_,k,a,ev,?_⟩
    · rintro ⟨_,_,_,_,_,nc⟩; cases ev.symm.trans nc; cases moves
    obtain ⟨_,op⟩ := a
    cases op <;> first | (rw [Exec.tcgen05,ev]; done) | exact (wr (wrs.mpr rfl)).elim
  | unit _ there =>
    obtain ⟨_,hu,_⟩ := Option.bind_eq_some_iff.mp there
    exact ((K.work _ (List.mem_of_getElem? hu)).1 line).elim

/-- **The word of Tensor Memory's address is settled**, and the bytes after it, which nothing reaches: the one store comes before
every load. -/
theorem settled_address (W : Whole T) (lo : 104 ≤ o) (hi : o < 1024) : Settled G (octet u o) := by
  have h := T.host
  have R := T.reach
  have steps : Steps ℓ := steps_all T.reckoned h
  have fetch : Fetches v := fetches_all v T.reckoned h
  have K : Kept v := Kept.full W.total
  have near (small : o < 108) : ∃ j < 4, octet u o = word' u j := ⟨o-104,by omega,by have : hand = 104 := rfl; rw [octet_inj]; omega⟩
  -- A load follows the one store of its CTA.
  have follows {y : E} (ay : G.In y (octet u o)) (loads' : ∃ t m, u = t.1.val ∧ kind t ≠ 5 ∧ (∃ c : Slot, (tape t (wins t))[m]? = some c ∧ c.spot = loads t) ∧
      m < (runs t).length ∧ ¬G.Writes y ∧ ¬G.IsNc y ∧ ∃ k a, G.ev y = .own t (t,m) k (.acc a) ∧ G.tcgen05 y = false) (small : o < 108) : ∃ e₀, G.Cause e₀ y ∧ G.wv e₀ = .num 0 ∧
        (∀ x, G.rf x (octet u o) y → ¬G.IsInit x) ∧ ∀ x, G.Writes x → ¬G.IsInit x → G.In x (octet u o) → x = e₀ := by
    obtain ⟨t,m,rfl,ne,⟨c,hc,spot⟩,lt,still,nc,k,_,ev,plain⟩ := loads'
    obtain ⟨e₀,t₀,k₀,q₀,ev₀,all,path⟩ := stored R K T.reckoned h T.won steps fetch lt (T.prior lt.le) hc spot ne
    obtain ⟨j,hj,e⟩ := near small
    have cause := v.admitted.base_cause (path ev plain) (Exec.proxy_own ev₀) (Exec.proxy_own ev)
    obtain ⟨_,fp,wr,_,_,real⟩ := Exec.own_facts ev₀
    refine ⟨e₀,cause,by simp [Exec.wv,Exec.acc?,ev₀,Op.mapR],fun x rf init => ?_,fun x wx nx ax => all x j hj wx nx (e ▸ ax)⟩
    refine v.admitted.no_read_init rf nc init (wr.mpr rfl)
      (by rw [e,Exec.In,fp]; exact octet_mem.mpr ⟨rfl,by omega,by omega⟩) real (by rintro rfl; exact still (wr.mpr rfl)) cause
  constructor
  · rintro ⟨x,y,wx,my,nx,ny,ax,ay,_,atom,xy,_⟩
    obtain ⟨small,_⟩ := address_step W lo hi (.inr wx) nx ax
    obtain ⟨j,hj,e⟩ := near small
    rcases (address_step W lo hi my ny ay).2 with wy | loads'
    · obtain rfl := word_write R T.reckoned h T.won steps fetch hj wx nx (e ▸ ax) wy ny (e ▸ ay)
      obtain ⟨_,_,_,_,_,_,_,_,_,_,ev⟩ := word_store R T.reckoned h T.won steps fetch hj wx nx (e ▸ ax)
      exact atom (.inl ⟨.inl ⟨_,_,_,_,_,_,_,ev,ev⟩,rfl,fun _ _ => ⟨fun _ => Iff.rfl,rfl⟩⟩)
    · obtain ⟨e₀,cause,_,_,all⟩ := follows ay loads' small
      obtain rfl := all x wx nx ax
      exact xy cause
  · intro x y rf data
    obtain ⟨wx,ry,ax,ay⟩ := v.admitted.wf.rf_wf _ _ _ rf
    have ny := Exec.Reads.not_init ry
    obtain ⟨small,wy | loads'⟩ := address_step W lo hi (.inl ry) ny ay
    · obtain ⟨j,hj,e⟩ := near small
      obtain ⟨_,_,_,_,_,_,_,_,_,_,ev⟩ := word_store R T.reckoned h T.won steps fetch hj wy ny (e ▸ ay)
      cases (Exec.own_facts ev).2.2.2.1.mp ry
    obtain ⟨e₀,_,value,late,all⟩ := follows ay loads' small
    rw [all x wx (late x rf) ax,value]; simp

/-! ## Parameters, and what nothing reaches -/

/-- **A byte of a variable without a home is a parameter's or nobody's**, and no call writes one. -/
theorem settled_param (T : Tale v (fun t => (runs t).length) wins) {n : String} : Settled G (.byte n none o) := by
  have read {e} (mem : G.IsMemOp e) (real : ¬G.IsInit e) (at_ : G.In e (.byte n none o)) : ¬G.Writes e ∧ ∃ q ∈ program.V.vars, q.name = n := by
    obtain ⟨t,m,p,r,D,pos,st⟩ := place_at T mem real at_
    refine ⟨fun wr => ?_,?_⟩
    · obtain ⟨t',m',r'',pos',row',hit⟩ := Project.Touch.write v.index.atName wr at_ real
      cases pos.symm.trans pos'
      obtain rfl := Option.some.inj (D.row.symm.trans row')
      obtain ⟨b,d,no⟩ := D.names hit
      cases b with
      | true => cases no rfl
      | false => obtain ⟨_,_,e⟩ := d; cases e
    · obtain ⟨w,hit⟩ := st.touch
      obtain ⟨b,d,_⟩ := D.names hit
      cases b with
      | true => exact d.2
      | false => obtain ⟨_,_,e⟩ := d; cases e
  constructor
  · rintro ⟨x,_,wx,_,nx,_,ax,_⟩
    exact (read (.inr wx) nx ax).1 wx
  · intro x y rf _ left
    obtain ⟨wx,ry,ax,ay⟩ := v.admitted.wf.rf_wf _ _ _ rf
    obtain ⟨_,q,hq,name⟩ := read (.inl ry) (Exec.Reads.not_init ry) ay
    by_cases nx : G.IsInit x
    · obtain ⟨l',val,ex⟩ := nx
      simp only [Exec.In,Exec.fp,ex,List.mem_singleton] at ax
      subst l'
      have value : val = ℓ.init program (.byte n none o) := v.index.part.events.initial_value ex
      rw [Exec.wv,ex] at left
      replace left : val = .leftover := left
      rw [value] at left
      revert left
      simp only [KLaunch.init,Loc.init]
      split
      · simp
      split
      · simp
      · rename_i none'
        have := List.find?_eq_none.mp none' q hq
        simp [name] at this
    · exact (read (.inr wx) nx ax).1 wx

/-- The locations settled in this file. -/
def Object : Loc → Prop
  | .meet .. | .cround .. | .bar .. | .wg .. => True
  | .byte _ none _ | .byte _ (some (_,some _)) _ => True
  | .byte n (some (_,none)) o => n = "__dynamic_shmem__0" → o < 1024
  | _ => False

/-- **The machine's words, the mbarriers, the address of Tensor Memory, the parameters and whatever the kernel does not name are
settled.** -/
theorem settled_object (W : Whole T) (is : Object l) : Settled G l := by
  have absent {n : String} {o : Nat} {pl : Option (Nat × Option Nat)} (some' : pl ≠ none) (no : ¬(n = "__dynamic_shmem__0" ∧ ∃ c, pl = some (c,none))) :
      Settled G (.byte n pl o) := by
    refine settled_absent v.admitted fun e mem real at_ => ?_
    obtain ⟨t,m,p,r,D,_,st⟩ := place_at T mem real at_
    obtain ⟨w,hit⟩ := st.touch
    obtain ⟨b,d,_⟩ := D.names hit
    cases b with
    | true => exact some' d.1
    | false => exact no d
  cases l with
  | meet | cround | bar | wg => exact settled_word W rfl
  | byte n pl o =>
    rcases pl with _ | ⟨c,_ | t⟩
    · exact settled_param T
    · by_cases name : n = "__dynamic_shmem__0"
      · subst name
        rcases Nat.lt_or_ge o 104 with low | high
        · exact settled_gauge W low
        · exact settled_address W high (is rfl)
      · exact absent (by simp) fun h => name h.1
    · exact absent (by simp) fun ⟨_,_,h⟩ => by cases h
  | _ => exact is.elim

/-- **Every location is one of the five parts**: those settled here, Tensor Memory with its allocators and hand-over bytes, the
input ring, the staging strips, and the global allocations. -/
theorem everywhere (W : Whole T) (tensor : ∀ l, Tensor.held l → Settled G l) (ring : ∀ u o, 33792 ≤ o → Settled G (octet u o))
    (staging : ∀ u o, 1024 ≤ o → o < 33792 → Settled G (octet u o)) (heap : ∀ k b, Settled G (.heap k b)) (l : Loc) : Settled G l := by
  cases l with
  | cell | alloc | hand => exact tensor _ rfl
  | heap => exact heap _ _
  | byte n pl o =>
    by_cases mine : Object (.byte n pl o)
    · exact settled_object W mine
    rcases pl with _ | ⟨c,_ | t⟩
    · exact (mine trivial).elim
    · obtain ⟨rfl,far⟩ : n = "__dynamic_shmem__0" ∧ 1024 ≤ o := by simpa [Object] using mine
      rcases Nat.lt_or_ge o 33792 with low | high
      · exact staging c o far low
      · exact ring c o high
    · exact (mine trivial).elim
  | _ => exact settled_object W trivial

end Lachesis.Fp4
