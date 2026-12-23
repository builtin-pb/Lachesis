import Proofs.Snapshot.Fp8Gemm.Result.Visit
import Proofs.Snapshot.Fp8Gemm.Output.Memory
import Proofs.Snapshot.Fp8Gemm.Result.Element

/-! # The scales the epilogue multiplies by

A row's scale and a single column scale come straight from the host's arrays. Where each column has its own, the lane of
the column's number loads it and stores it in the shared row, and every lane loads the 32 it needs from there after
barrier 1, so its bytes are the host's by one copy. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Reader Output Named Traffic
open Defined.Tile (mine site)

set_option maxRecDepth 64000

section
set_option maxHeartbeats 20000000

/-- The line of a strip's first load of column scales. -/
def rowLoads : Nat → Nat | 0 => 1387 | 1 => 1503 | 2 => 1614 | _ => 1725

/-- The row's scale from the last load on; the single column scale from its load, and from its moves on. -/
theorem row_kept : (Region.span 1335 1825 [1237,1333,1334] [1051]).check Cells.anywhere program.body = true := by by_reduction
theorem one_kept : (Region.span 1338 1825 [1337] [1085]).check (visits false) program.body = true := by by_reduction
theorem moved : (List.range 31).all (fun m => program.body[1355+m]? == some (none,.alu .mov (1097+m) [.reg 1085]) &&
    (Region.span (1356+m) 1825 [1355+m] [1097+m]).check (visits false) program.body) = true := by by_reduction
theorem many_kept : (List.range 4).all (fun s => (List.range 8).all fun j =>
    program.body[rowLoads s+j]? == some (none,.ld .weak (.sp .shared) 4 ((List.range 4).map fun m => colScale (4*j+m)) (.shared (34304+128*s+16*j))) &&
    (Region.span (rowLoads s+j+1) ((sheet s).store+3) [rowLoads s+j] ((List.range 4).map fun m => colScale (4*j+m))).check (visits true) program.body) = true := by
  by_reduction
theorem scale_lines : program.body[1236]? = some (none,.ld .weak (.sp .global) 4 [1051] (.disp 27 64 0)) ∧
    program.body[1334]? = some (none,.ld .weak (.sp .global) 4 [1051] (.disp 1045 64 0)) ∧ program.body[1333]? = some (some (1083,true),.bra 1335) ∧
    program.body[1337]? = some (none,.ld .weak (.sp .global) 4 [1085] (.disp 30 64 0)) ∧
    program.body[1346]? = some (none,.ld .weak (.sp .global) 4 [1091] (.disp 1050 64 0)) ∧
    program.body[1347]? = some (none,.st .weak (.sp .shared) 4 (.disp 935 32 33280) [.reg 1091]) ∧
    program.body[1237]? = some (none,.bra 1335) ∧
    descends program.body 1236 1 = true ∧ (Region.span 1347 1347 [1345,1346] [1091]).check Cells.anywhere program.body = true ∧
    program.body[1345]? = some (some (1090,true),.bra 1347) :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Cells.Full v win) {t t' : Thread ℓ} {i j k p s q e d : Nat} {r n : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog program) t
include F

/-- What a visit's scale loads find in their registers. -/
theorem found (four : 4 ≤ t.2.val/32) (at_ : v.Within t i k) (lt : k < (runs t).length) (tile : mine ℓ t.1 (site v t i).1 (site v t i).2 = (r,n))
    (lo : 1235 < ((v.run t).st k).pc) (hi : ((v.run t).st k).pc ≤ 1346) :
    ((v.run t).st k).regs 1045 = some ((word ℓ 1280 8+4*(128*r+t.2.val%128))%2^64) ∧
      ((v.run t).st k).regs 1050 = some ((word ℓ 1296 8+4*(128*n+t.2.val%128))%2^64) ∧
      ((v.run t).st k).regs 27 = some (word ℓ 1280 8) ∧ ((v.run t).st k).regs 30 = some (word ℓ 1296 8) := by
  obtain ⟨-,-,a,b,c,d,-⟩ := Defined.Scale.computed v F.total lt.le ((Full.out F).ready lt.le) ((Full.out F).clean lt) F.sch (Cells.epilogue h four) at_ tile lo hi
  exact ⟨a,b,c,d⟩

/-- A read of the host's inputs reads what the launch put there. -/
theorem from_start {x : E} {l : Loc} (rd : G.Reads x) (at_ : G.In x l) {m : Nat} (loc : ℓ.allocLoc 1 m = some l) (inp : Input ℓ c m) :
    ∃ s, G.IsInit s ∧ G.In s l ∧ G.rf s l x ∧ (G.wv s).obj = false := by
  obtain ⟨s,rf⟩ := v.admitted.wf.rf_total x l rd at_
  obtain ⟨ws,_,as,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  obtain ⟨κ,A,_,_,_,rfl⟩ := allocLoc_byte loc
  by_cases init : G.IsInit s
  · obtain ⟨l',val,es⟩ := id init
    simp only [Exec.In,Exec.fp,es,List.mem_singleton] at as
    subst l'
    have value := v.index.part.events.initial_value es
    refine ⟨s,init,by simp [Exec.In,Exec.fp,es],rf,?_⟩
    have held := inp.1
    unfold Held at held
    rw [loc] at held
    simp only [Option.any_some,bne_iff_ne] at held
    obtain ⟨y,hy⟩ := KLaunch.init_byte (ℓ := ℓ) (d := program) (l := .heap κ (m-A.base)) (by simp [Loc.ByteAt]) held
    simp only [Exec.wv,es]
    rw [value]
    exact (congrArg Val.obj hy.2).trans rfl
  exfalso
  rcases (Full.out F).outer_access (.inr ws) init as (by simp [Outer]) with ⟨_,_,_,sent⟩|⟨no,_⟩
  · exact sent.apart (.inl ⟨m,loc,inp⟩)
  exact no ws

/-- **A load of a scale** returns a number, which its register holds, from the launch's bytes. -/
theorem global_load {ad : Src Nat} {A : Nat} (lt : j < (runs t).length)
    (site' : program.body[((v.run t).st j).pc]? = some (none,.ld .weak (.sp .global) 4 [d] ad))
    (val : ((v.run t).st j).val Eₜ ad = some (A % 2^64)) (inp : ∀ x < 4, Input ℓ c (A+x)) :
    ∃ x y fp, G.ev x = .own t (t,j) 0 (.acc ⟨fp,.read .weak .ret (.num y)⟩) ∧ y < 2^32 ∧ ((v.run t).st (j+1)).regs d = some y ∧
      ∀ z < 4, ∃ g, ℓ.allocLoc 1 (A+z) = some g ∧ fp[z]? = some g ∧ ∃ s, G.IsInit s ∧ G.In s g ∧ G.rf s g x := by
  have w := Full.out F
  obtain ⟨cs,step⟩ := w.record lt site'
  simp only [Instr.step,loadStep,val,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,List.length_cons,List.length_nil,Nat.zero_add] at step
  obtain ⟨ls,elems,_,⟨len,loaded⟩,row,next⟩ := step
  rw [Env.elems_one] at elems
  obtain ⟨fp,bytes,rfl⟩ := Option.map_eq_some_iff.mp elems
  obtain ⟨⟨y',m⟩,rfl⟩ := List.length_eq_one_iff.mp len
  obtain ⟨x,_,hx⟩ := w.event (t := t) (i := j) (k := 0) (m := 0) (by rw [ownAt,List.getElem?_eq_getElem lt,← row]; rfl)
  replace hx : G.ev x = .own t (t,j) 0 (.acc ⟨fp,.read .weak .ret y'⟩) := hx
  have places : ∀ z < 4, ∃ g, ℓ.allocLoc 1 (A+z) = some g ∧ fp[z]? = some g := by
    intro z hz
    obtain ⟨g,hg⟩ : ∃ g, ℓ.allocLoc 1 (A+z) = some g := by
      have := (inp z hz).1
      unfold Held at this
      cases eq : ℓ.allocLoc 1 (A+z) with
      | none => rw [eq] at this; simp at this
      | some l' => exact ⟨l',rfl⟩
    refine ⟨g,hg,?_⟩
    obtain ⟨_,B,hB,lo,hi,_⟩ := allocLoc_byte hg
    have small := h.admits.2.2.2.2.1 B (List.mem_of_getElem? hB)
    unfold Env.bytes at bytes
    obtain ⟨_,_,all⟩ := Option.bind_eq_some_iff.mp bytes
    have one := (mapM_getElem? all).2 z
    rw [List.getElem?_range hz,Option.bind_some,Nat.mod_eq_of_lt (by omega)] at one
    rw [← one]
    cases loc : (Eₜ).locate (.sp .global) 1 (A+z) with
    | some l =>
      have := KDecoded.global_alloc (ps := params) rfl held_param loc
      rw [← this,hg]
    | none =>
      exfalso
      have count := (mapM_getElem? all).1
      rw [loc] at one
      have : z < fp.length := by simp only [List.length_range] at count; omega
      rw [List.getElem?_eq_getElem this] at one; cases one
  have fpx : G.fp x = fp := by rw [Exec.fp,hx]; rfl
  have rd : G.Reads x := by rw [Exec.Reads,Exec.acc?,hx]; rfl
  have size : fp.length = 4 := by
    unfold Env.bytes at bytes
    obtain ⟨_,_,all⟩ := Option.bind_eq_some_iff.mp bytes
    have count := (mapM_getElem? all).1
    simp only [List.length_range] at count; omega
  have source : ∀ z < 4, ∃ g, ℓ.allocLoc 1 (A+z) = some g ∧ fp[z]? = some g ∧ ∃ s, G.IsInit s ∧ G.In s g ∧ G.rf s g x ∧ (G.wv s).obj = false := by
    intro z hz
    obtain ⟨g,hg,at_⟩ := places z hz
    exact ⟨g,hg,at_,from_start F rd (by rw [Exec.In,fpx]; exact List.mem_of_getElem? at_) hg (inp z hz)⟩
  obtain ⟨num,hn⟩ : ∃ num, G.rv x = .num num := by
    refine (v.admitted.wf.rv_wf x rd).number fun w' l' rf' => ?_
    have mem := (v.admitted.wf.rf_wf _ _ _ rf').2.2.2
    rw [Exec.In,fpx] at mem
    obtain ⟨z,hz⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨g,_,at_,s,_,_,rf,plain⟩ := source z (by rw [← size]; exact (List.getElem?_eq_some_iff.mp hz).1)
    cases hz.symm.trans at_
    rwa [v.admitted.wf.rf_unique _ _ _ _ rf' rf]
  have rv : G.rv x = y' := by simp [Exec.rv,Exec.acc?,hx,Op.rv?]
  have eq : y' = .num num := rv.symm.trans hn
  subst eq
  have small : num < 2^32 := by
    have lim := v.admitted.rv_num_lt rd hn
    have bits : ∀ l ∈ fp, (G.space l).bits = 8 := by
      intro l hl
      obtain ⟨z,hz⟩ := List.mem_iff_getElem?.mp hl
      obtain ⟨g,loc,at_,_⟩ := source z (by rw [← size]; exact (List.getElem?_eq_some_iff.mp hz).1)
      cases hz.symm.trans at_
      obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte loc
      have ⟨_,_,_,_,_,_,_,space,_⟩ := v.index.part.events
      rw [space]; rfl
    rw [fpx] at lim
    obtain ⟨a₀,a₁,a₂,a₃,rfl⟩ := List.length_eq_four.mp size
    simpa [bits] using lim
  refine ⟨x,num,fp,hx,small,?_,fun z hz => ?_⟩
  · rw [← next]
    have := loaded _ (List.mem_singleton_self _)
    simp only [Loaded] at this
    subst this
    simp [TState.set,TState.adv]; omega
  obtain ⟨g,hg,at_,s,init,ins,rf,_⟩ := source z hz
  exact ⟨g,hg,at_,s,init,ins,rf⟩

/-- **The row's scale.** -/
theorem row_read (four : 4 ≤ t.2.val/32) (at_ : Cells.Event v t p i k) (lo : 1335 ≤ p) (hi : p ≤ 1825)
    (tile : mine ℓ t.1 (site v t i).1 (site v t i).2 = (r,n)) (inside : 128*r+t.2.val%128 < M ℓ) :
    ∃ x y, (∃ j < k, ∃ fp, G.ev x = .own t (t,j) 0 (.acc ⟨fp,.read .weak .ret (.num y)⟩)) ∧ ((v.run t).st k).regs rowScale = some y ∧ G.rv x = .num y ∧
      ∀ z < 4, Supplied G x z (scale ℓ (word ℓ 1280 8) (word ℓ 1288 1 == 1) (128*r+t.2.val%128) z) := by
  have w := Full.out F
  have role := Cells.epilogue h four
  obtain ⟨load₁,load₂,guard₂,-,-,-,skip,down,-⟩ := scale_lines
  obtain ⟨j,before,en,here,inside',keep⟩ := entered_by F (Cells.follows t) at_ role row_kept lo hi (by decide)
  -- either way a load of the row's own entry precedes the region
  have use {j' A : Nat} {ad : Src Nat} (lt : j' < k) (site' : program.body[((v.run t).st j').pc]? = some (none,.ld .weak (.sp .global) 4 [1051] ad))
      (val : ((v.run t).st j').val Eₜ ad = some (A % 2^64)) (inp : ∀ x < 4, Input ℓ c (A+x))
      (after : ((v.run t).st (j+1)).regs 1051 = ((v.run t).st (j'+1)).regs 1051)
      (eq : ∀ z < 4, ∀ g, ℓ.allocLoc 1 (A+z) = some g → scale ℓ (word ℓ 1280 8) (word ℓ 1288 1 == 1) (128*r+t.2.val%128) z = some g) :
      ∃ x y, (∃ j < k, ∃ fp, G.ev x = .own t (t,j) 0 (.acc ⟨fp,.read .weak .ret (.num y)⟩)) ∧ ((v.run t).st k).regs rowScale = some y ∧ G.rv x = .num y ∧
      ∀ z < 4, Supplied G x z (scale ℓ (word ℓ 1280 8) (word ℓ 1288 1 == 1) (128*r+t.2.val%128) z) := by
    obtain ⟨x,y,fp,hx,_,reg,all⟩ := global_load F (lt.trans at_.live) site' val inp
    refine ⟨x,y,⟨j',lt,fp,hx⟩,(keep 1051 (by simp)).trans (after.trans reg),by simp [Exec.rv,Exec.acc?,hx,Op.rv?],fun z hz => ?_⟩
    obtain ⟨g,hg,at',s,init,ins,rf⟩ := all z hz
    rw [eq z hz g hg]
    exact ⟨s,g,by rw [Exec.fp,hx]; exact at',rf,s,init,ins,.refl⟩
  have live : j < (runs t).length := before.trans at_.live
  simp only [List.mem_cons,List.not_mem_nil,or_false] at en
  have switches := Defined.Scale.switches v F.total live.le (w.ready live.le) (w.clean live) F.sch role here.visit
  rcases en with pc|pc|pc
  · -- one scale for all rows
    obtain ⟨le,up⟩ := (v.run t).descend (by rw [v.start]; rfl) (F.real t) down live pc (m := 1) le_rfl
    have at' : ((v.run t).st (j-1)).pc = 1236 := by omega
    have flag := switches.1 (by omega) (by omega)
    have first := (v.header t role at_.visit.bound (at_.visit.lo.trans at_.live.le)).1
    have low : v.head t i ≤ j-1 := by
      rcases here.visit.lo.eq_or_lt with e|lt
      · rw [e,pc] at first; exact absurd first (by decide)
      omega
    have found := found F four (k := j-1) ⟨here.visit.bound,low,(Nat.sub_le _ _).trans_lt here.visit.hi⟩ (by omega) tile (by omega) (by omega)
    refine use (j' := j-1) (A := word ℓ 1280 8) (by omega) (by rw [at']; exact load₁) ?_
      (fun x hx => Output.rowScale (n := x) h (by unfold scalesA; rw [flag]; simpa using hx)) ?_ fun z hz g hg => by
        unfold scale; simp only [flag]; simpa using hg
    · simp [TState.val,found.2.2.1,ofInt]; omega
    rw [show j-1+1 = j by omega]
    exact w.frame (t := t) (k := j) (by have := at_.live; omega) (by rw [pc]; exact skip) (by simp [Instr.dsts])
  · -- the last guard lets a row of the matrix pass
    exfalso
    obtain ⟨z,flag,test⟩ := Defined.Scale.row_test v F.total live.le (w.ready live.le) (w.clean live) F.sch role here.visit tile
      (p := 1334) (d := 1083) (by decide) (.inr pc)
    have go := ((v.run t).jump (v.start t) guard₂ pc flag (by have := at_.live; omega)).1
    rw [ite_eq_left (test.mpr inside)] at go
    have := (inside' (j+1) (by omega) (by omega)).1
    omega
  have per := switches.2.1 (by omega) (by omega)
  have found := found F four here.visit live tile (by omega) (by omega)
  refine use (j' := j) (A := word ℓ 1280 8 + 4*(128*r+t.2.val%128)) before (by rw [pc]; exact load₂) ?_
    (fun x hx => by
      have := Output.rowScale (n := 4*(128*r+t.2.val%128)+x) h (by unfold scalesA; rw [ite_eq_left per]; omega)
      rwa [← Nat.add_assoc] at this) rfl fun z hz g hg => by unfold scale; simpa [per] using hg
  simp [TState.val,found.1,ofInt]; omega

/-- A stage's store is in the visit its thread counts. -/
theorem stored_visit {x : E} {off n : Nat} (st : Stored v x t i q off n) : ∃ m, v.Within t m i ∧ laps v t i = m := by
  have w := Full.out F
  have site' := store_site st.site
  obtain ⟨_,_,_,_,row,_⟩ := w.emits st.live (by rw [st.pc]; exact site')
  obtain ⟨four,m,at_⟩ := w.visit row (by simp) (by rw [st.pc]; revert site'; clear * -; revert q; decide) (by rw [st.pc]; revert site'; clear * -; revert q; decide)
  exact ⟨m,at_,visit_laps (Cells.epilogue h four) at_ st.live.le⟩

omit F in
/-- A staged byte is stored at one line. -/
theorem one_line {t q q' off off' n n' : Nat} (x : StoreAt t q off n) (y : StoreAt t q' off' n') (hx : off ≤ j ∧ j < off+n*4)
    (hy : off' ≤ j ∧ j < off'+n'*4) : q = q' := by
  rcases x with ⟨rfl,rfl,rfl⟩|⟨rfl,s,hs,m,hm,rfl,rfl⟩ <;> rcases y with ⟨rfl,rfl,rfl⟩|⟨rfl,s',hs',m',hm',rfl,rfl⟩
  · rfl
  · have := cell_bound (t := t) hm'; unfold scalar Traffic.vector at *; omega
  · have := cell_bound (t := t) hm; unfold scalar Traffic.vector at *; omega
  have a := cell_bound (t := t) hm
  have b := cell_bound (t := t) hm'
  have eq : s = s' ∧ Traffic.cell t m = Traffic.cell t m' := by unfold Traffic.vector at *; omega
  obtain ⟨rfl,eq⟩ := eq
  have := congrArg (Traffic.cell t) eq
  rw [cell_cell,cell_cell] at this
  rw [this]

/-- **A staged byte is read from the store of the visit**: the earlier visits' stores of the byte come before that store, and the later
visits' after the read. -/
theorem staged_from {x y : E} {off n home : Nat} (st : Stored v x t i q off n) (ax : G.In x (octet home j)) (lo : 512 ≤ j) (hi : j < 33792)
    (ry : G.Reads y) (ay : G.In y (octet home j)) (ny : ¬G.IsInit y) (nc : ¬G.IsNc y) (wy : ¬G.Writes y) (before : G.Cause x y)
    (after : ∀ {e i' off' n'}, Stored v e t i' q off' n' → laps v t i < laps v t i' → G.Cause y e) : G.rf x (octet home j) y := by
  have w := Full.out F
  obtain ⟨_,_,ex⟩ := st.ev
  have wx : G.Writes x := by simp [Exec.Writes,Exec.acc?,ex,Op.mapR,Op.writes]
  have nx : ¬G.IsInit x := by rintro ⟨_,_,no⟩; rw [ex] at no; cases no
  obtain ⟨t₁,i₁,q₁,off₁,n₁,rfl,l₁,r₁,s₁⟩ := stored v wx nx ax lo hi
  have one : t = t₁ ∧ i = i₁ := by
    obtain ⟨_,_,e₁⟩ := s₁.ev
    rw [ex] at e₁
    injection e₁ with a b
    exact ⟨a,(Prod.mk.inj b).2⟩
  obtain ⟨rfl,rfl⟩ := one
  obtain rfl : q = q₁ := st.pc.symm.trans s₁.pc
  refine Exec.rf_between v.admitted ry ay ny nc wx ax nx (by rintro rfl; exact wy wx) before fun e we ae ne diff => ?_
  obtain ⟨t',i',q',off',n',same,l',r',s'⟩ := stored v we ne ae lo hi
  have four := w.stores st
  have four' := w.stores s'
  have tid (u : Thread ℓ) : u.2.val < 256 := u.2.isLt.trans_eq (Scheduler.threads h)
  obtain rfl : t' = t := by
    have : t'.2.val%128 = t.2.val%128 := by
      rcases store_of s₁.site l₁ r₁ with ⟨_,g,e⟩|⟨s,hs,_,_,_,g,g',e⟩ <;>
        rcases store_of s'.site l' r' with ⟨_,g₂,e₂⟩|⟨s₂,hs₂,_,_,_,g₂,g₂',e₂⟩ <;>
        (try unfold strip at *) <;> omega
    have := tid t; have := tid t'
    exact Prod.ext (Fin.ext same) (Fin.ext (by omega))
  obtain rfl := one_line s'.site s₁.site ⟨l',r'⟩ ⟨l₁,r₁⟩
  obtain ⟨_,_,ee⟩ := s'.ev
  rcases Nat.lt_trichotomy i' i with lt|rfl|gt
  · exact .inl (v.admitted.base_cause (Exec.CausalPo.ordinary (v.index.part.events.order ee ex (.inl lt)) (by rw [Exec.tcgen05,ee])
      (by rw [Exec.tcgen05,ex])).base (by simp [Exec.proxy,ee]) (by simp [Exec.proxy,ex]))
  · exact (diff (w.one_write s' s₁ ae ax)).elim
  refine .inr (after s' (lt_of_le_of_ne (tally.mono _ gt.le) fun eq => ?_))
  obtain ⟨_,x₁,rfl⟩ := stored_visit F s'
  obtain ⟨_,x₂,rfl⟩ := stored_visit F st
  rw [← eq] at x₁
  exact gt.ne' (w.same_record four x₁ x₂ s'.live st.live (s'.pc.trans st.pc.symm))

/-- The store of a column's scale: what it stores. -/
theorem scale_store {j : Nat} (lt : j < (runs t).length) (pc : ((v.run t).st j).pc = 1347) {y : Nat} (reg : ((v.run t).st j).regs 1091 = some y)
    (small : y < 2^32) : ∃ x, Stored v x t j 1347 (scalar t.2) 1 ∧ G.ev x = .own t (t,j) 0 (.acc ⟨bytes t.1 (scalar t.2) 4,.write .weak y⟩) := by
  have w := Full.out F
  obtain ⟨off,m,st,at_,row,len,cells⟩ := w.emits lt (by rw [pc]; decide)
  rw [pc] at at_
  obtain ⟨rfl,rfl⟩ := scalar_only at_
  obtain ⟨val,here⟩ := cells 0 (by omega)
  obtain ⟨x,_,hx⟩ := w.event (t := t) (i := j) (k := 0) (m := 0) (by rw [ownAt,row]; exact here)
  obtain ⟨⟨⟩,step⟩ := w.record lt (by rw [pc]; exact scale_lines.2.2.2.2.2.1)
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,List.mapM_cons,List.mapM_nil,
    TState.val,reg,Option.bind_some] at step
  obtain ⟨_,_,ls,elems,row',_⟩ := step
  have eq := (List.getElem?_eq_getElem lt).symm.trans row
  rw [← row'] at eq
  have st' := (List.cons.inj (StepOut.mk.inj (Option.some.inj eq)).1).1
  obtain ⟨l,rfl⟩ : ∃ l, ls = [l] := List.length_eq_one_iff.mp (elems_length elems)
  rw [← st'] at here
  simp only [List.zip_cons_cons,List.zip_nil_right,List.map_cons,List.map_nil,List.getElem?_cons_zero,Option.some.injEq,Ev.acc.injEq,
    Access.mk.injEq,Op.write.injEq,true_and] at here
  have val' : val = y := by rw [← here.2]; exact Nat.mod_eq_of_lt small
  subst val'
  exact ⟨x,⟨pc,lt,at_,_,_,hx⟩,hx⟩

/-- **A lane of the CTA has its column's scale in the shared row** before any lane that has met it at barrier 1 in the visit. -/
theorem column_stored (four : 4 ≤ t.2.val/32) (at_ : v.Within t i k) (live : k < (runs t).length) (meets : used runs t k ≥ uses (vec ℓ)*i+1)
    (yes : vec ℓ = true) (tile : mine ℓ t.1 (site v t i).1 (site v t i).2 = (r,n)) {f : Nat} (hf : f < 128)
    (row : 128*r < M ℓ) (col : 128*n+f < N ℓ) {ev : Ev Loc} {st : Nat} {y : E} (hy : G.ev y = .own t (t,k) st ev) :
    ∃ x m, Stored v x (Output.seat h t.1 f hf) m 1347 (33280+4*f) 1 ∧ laps v (Output.seat h t.1 f hf) m = i ∧ used runs (Output.seat h t.1 f hf) m < used runs t k ∧
      ∃ num, G.ev x = .own (Output.seat h t.1 f hf) (Output.seat h t.1 f hf,m) 0 (.acc ⟨bytes t.1 (33280+4*f) 4,.write .weak num⟩) ∧ num < 2^32 ∧
        ∀ z < 4, ∃ g, ℓ.allocLoc 1 (word ℓ 1296 8 + 4*(128*n+f)+z) = some g ∧
          ∃ s, G.IsInit s ∧ G.In s g ∧ Copies G (s,g) (x,octet t.1 (33280+4*f+z)) := by
  have w := Full.out F
  let t' := Output.seat h t.1 f hf
  have lane : t'.2.val%128 = f := by change (128+f)%128 = f; omega
  have four' : 4 ≤ t'.2.val/32 := by change 4 ≤ (128+f)/32; omega
  have role' := Cells.epilogue h four'
  obtain ⟨_,_,k',hit,eq,_⟩ := partner (v := v) (t := t') (m := uses (vec ℓ)*i) four' four rfl hy (by omega)
  obtain ⟨lk,meet⟩ := meeting v hit
  have pc := opening (vec ℓ) yes _ meet (level (m' := i) (q := 0) ((w.turned lk).2.symm.trans eq) (stages (vec ℓ) _ meet).1
    (by cases vec ℓ <;> decide)).2
  obtain ⟨three,down⟩ := (v.run t').descend (by rw [v.start]; rfl) (w.real t') (List.all_eq_true.mp pieces (1347,3) (by decide)) lk pc (m := 3) le_rfl
  have pc' : ((v.run t').st (k'-3)).pc = 1347 := down
  have lt' : k'-3 < (runs t').length := by omega
  -- the store's visit
  obtain ⟨m,wit⟩ : ∃ m, v.Within t' m (k'-3) := by
    obtain ⟨_,_,_,_,row',_⟩ := w.emits lt' (by rw [pc']; decide)
    exact (w.visit row' (by simp) (by rw [pc']; decide) (by rw [pc']; decide)).2
  have lap : laps v t' (k'-3) = i := by
    have small : stage (vec ℓ) ((v.run t').st k').pc < uses (vec ℓ) := (stages (vec ℓ) _ meet).1
    have one := (level (m' := i) (q := 0) ((w.turned lk).2.symm.trans eq) small (by cases vec ℓ <;> decide)).1
    have : laps v t' k' = laps v t' (k'-3) := by
      have go : ∀ d ≤ 3, laps v t' (k'-3+d) = laps v t' (k'-3) := by
        intro d hd
        induction d with
        | zero => rfl
        | succ d ih =>
          have at' := ((v.run t').descend (by rw [v.start]; rfl) (w.real t') (List.all_eq_true.mp pieces (1347,3) (by decide)) lk pc (m := 3-d) (by omega)).2
          rw [show k'-(3-d) = k'-3+d by omega] at at'
          rw [← Nat.add_assoc,laps,tally,← laps,ih (by omega),show (((v.run t').st (k'-3+d)).pc == 1852) = false by rw [at']; simp; omega]
          rfl
      have := go 3 le_rfl
      rwa [show k'-3+3 = k' by omega] at this
    exact this.symm.trans one
  obtain rfl : m = i := (visit_laps role' wit lt'.le).symm.trans lap
  -- its number, loaded just above it
  obtain ⟨-,-,-,-,load,-,-,-,region,guard⟩ := scale_lines
  obtain ⟨l,before,en,here,all',keep⟩ := entered_by F (p := 1347) (z := 1347) (Cells.follows t') (⟨wit,lt',pc'⟩ : Cells.Event v t' 1347 m (k'-3)) role' region le_rfl le_rfl (by decide)
  have ll : l < (runs t').length := before.trans lt'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at en
  have tile' : mine ℓ t'.1 (site v t' m).1 (site v t' m).2 = (r,n) := by rw [← w.same_site (t := t) (t' := t') rfl (Cells.epilogue h four) (Cells.epilogue h four') at_ live.le wit lt'.le]; exact tile
  have at' : ((v.run t').st l).pc = 1346 := by
    rcases en with pl|pl
    swap; · exact pl
    exfalso
    obtain ⟨z,flag,test⟩ := Defined.Scale.column_test v F.total ll.le (w.ready ll.le) (w.clean ll) F.sch role' here.visit tile' (.inl pl)
    have go := ((v.run t').jump (v.start t') guard pl flag (by omega)).1
    rw [ite_eq_left (test.mpr ⟨row,by rw [lane]; exact col⟩)] at go
    have := (all' (l+1) (by omega) (by omega)).1
    omega
  have addr := (found F four' here.visit ll tile' (by omega) (by omega)).2.1
  rw [lane] at addr
  have scales : scalesB ℓ = N ℓ := by unfold scalesB; rw [ite_eq_left (by simpa [vec] using yes)]
  obtain ⟨r₀,num,fp,hr,small,reg,all⟩ := global_load F (d := 1091) (A := word ℓ 1296 8 + 4*(128*n+f)) ll (by rw [at']; exact load)
    (by simp [TState.val,addr,ofInt]; omega) (fun x hx => by
      have := columnScale (n := 4*(128*n+f)+x) h (by rw [scales]; omega)
      rwa [← Nat.add_assoc] at this)
  obtain ⟨x,sx,ex⟩ := scale_store F lt' pc' ((keep 1091 (by simp)).trans reg) small
  have place : scalar t'.2 = 33280+4*f := by unfold scalar; rw [lane]
  rw [place] at sx ex
  refine ⟨x,k'-3,sx,lap,?_,num,ex,small,fun z hz => ?_⟩
  · refine (used_mono (runs := runs) (t := t') (show k'-3 ≤ k' by omega)).trans_lt ?_
    rw [eq]; omega
  obtain ⟨g,hg,at₀,s,init,ins,rf⟩ := all z hz
  refine ⟨g,hg,s,init,ins,r₀,z,rf,by simp [Exec.Writes,Exec.acc?,ex,Op.mapR,Op.writes],by rw [Exec.fp,hr]; exact at₀,?_,.inr
    ⟨v.index.part.events.order hr ex (.inl before),by simp [Exec.wv,Exec.rv,Exec.acc?,ex,hr,Op.mapR,Op.rv?]⟩⟩
  change (G.fp x)[z]? = some (octet t.1 (33280+4*f+z))
  rw [Exec.fp,ex]
  change (bytes t.1 (33280+4*f) 4)[z]? = _
  rw [Gemm.bytes,Dynamic.bytes,List.getElem?_map,List.getElem?_range hz]
  rfl

omit F in
theorem scale_regs : ∀ j < 8, ((List.range 4).map fun m => colScale (4*j+m)).Nodup := by decide

omit F in
/-- What a load of several words does with each. -/
theorem load_each {e : Env Nat Loc} {s z : State} {out : StepOut Loc} {sp : Win} {ds : List Nat} {ad : Src Nat} {A m d : Nat} {loc : Nat → Loc}
    (run : Took e s (.ld .weak sp 4 ds ad) out z) (val : s.val e ad = some A) (once : ds.Nodup) (hd : ds[m]? = some d)
    (there : ∀ q < 4, e.locate sp 1 (A+m*4+q) = some (loc q)) :
    ∃ y n, Loaded 4 y n ∧ (out.own[0]?).bind (·[m]?) = some (.acc ⟨(List.range 4).map loc,.read .weak .ret y⟩) ∧ z.regs d = some n := by
  obtain ⟨cs,step⟩ := run
  have hm : m < ds.length := (List.getElem?_eq_some_iff.mp hd).1
  simp only [Instr.step,loadStep,val,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨ls,elems,_,⟨len,loaded⟩,rfl,rfl⟩ := step
  unfold Env.elems at elems
  obtain ⟨_,_,elems⟩ := Option.bind_eq_some_iff.mp elems
  have one := (mapM_getElem? elems).2 m
  rw [List.getElem?_range hm,Option.bind_some,mapM_some (g := loc) (fun q hq => there q (List.mem_range.mp hq))] at one
  obtain ⟨y,hy⟩ : ∃ y, cs[m]? = some y := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  have both : (ls.zip cs)[m]? = some ((List.range 4).map loc,y) := List.getElem?_zip_eq_some.mpr ⟨one.symm,hy⟩
  refine ⟨y.1,y.2,loaded y (List.mem_of_getElem? hy),?_,fold_set once hd hy s⟩
  simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map,both,Option.map_some]

/-- A load of four column scales from the shared row. -/
theorem shared_load {j m : Nat} (hs : s < 4) (hj : j < 8) (hm : m < 4) (lt : k < (runs t).length) (pc : ((v.run t).st k).pc = rowLoads s+j) :
    ∃ x y z, G.ev x = .own t (t,k) 0 (.acc ⟨bytes t.1 (33280+4*(32*s+(4*j+m))) 4,.read .weak .ret y⟩) ∧ Loaded 4 y z ∧
      ((v.run t).st (k+1)).regs (colScale (4*j+m)) = some z := by
  have w := Full.out F
  have ok := List.all_eq_true.mp (List.all_eq_true.mp many_kept s (List.mem_range.mpr hs)) j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  have address : ((v.run t).st k).val Eₜ (.shared (34304+128*s+16*j)) = some (base (ℓ.clusters.rank t.1) (33280+128*s+16*j)) :=
    congrArg some (show ℓ.clusters.rank t.1 * PTX.ctaSharedWindow + (34304+128*s+16*j) = _ by unfold base; omega)
  obtain ⟨y,z,loaded,here,reg⟩ := load_each (w.record lt (by rw [pc]; exact ok.1)) address (scale_regs j hj)
    (m := m) (by rw [List.getElem?_map,List.getElem?_range hm]; rfl) (loc := fun q => octet t.1 (33280+4*(32*s+(4*j+m))+q)) (fun q hq => by
      rw [base_add,base_add]
      refine (h.located layout (t := t.2) .here (by omega) (by decide) (Nat.mod_one _)).trans ?_
      rw [show 33280+128*s+16*j+m*4+q = 33280+4*(32*s+(4*j+m))+q by omega])
  obtain ⟨x,_,hx⟩ := w.event (t := t) (i := k) (k := 0) (m := m) (by rw [ownAt,List.getElem?_eq_getElem lt]; exact here)
  exact ⟨x,y,z,hx,loaded,reg⟩

/-- The one scale of all columns. -/
theorem single_read (four : 4 ≤ t.2.val/32) (at_ : Cells.Event v t p i k) (lo : 1338 ≤ p) (hi : p ≤ 1825) (no : vec ℓ = false) (f : Nat) :
    ∃ x y, (∃ j < k, ∃ fp, G.ev x = .own t (t,j) 0 (.acc ⟨fp,.read .weak .ret (.num y)⟩)) ∧ ((v.run t).st k).regs 1085 = some y ∧ G.rv x = .num y ∧
      ∀ z < 4, Supplied G x z (scale ℓ (word ℓ 1296 8) (word ℓ 1304 1 == 1) f z) := by
  have w := Full.out F
  have follow := follows_vec F t
  rw [no] at follow
  obtain ⟨j,before,en,here,-,keep⟩ := entered_by F follow at_ (Cells.epilogue h four) one_kept lo hi (by decide)
  have pc : ((v.run t).st j).pc = 1337 := by simpa using en
  have flag : (word ℓ 1304 1 == 1) = false := no
  have live : j < (runs t).length := before.trans at_.live
  have found := (found F four here.visit live rfl (by omega) (by omega)).2.2.2
  have one : scalesB ℓ = 1 := by unfold scalesB; rw [ite_eq_right (by simpa using flag)]
  obtain ⟨x,y,fp,hx,_,reg,all⟩ := global_load F (d := 1085) (A := word ℓ 1296 8) live (by rw [pc]; exact scale_lines.2.2.2.1)
    (by simp [TState.val,found,ofInt]; omega) (fun x hx => columnScale (n := x) h (by rw [one]; simpa using hx))
  refine ⟨x,y,⟨j,before,fp,hx⟩,(keep 1085 (by simp)).trans reg,by simp [Exec.rv,Exec.acc?,hx,Op.rv?],fun z hz => ?_⟩
  obtain ⟨g,hg,at',s,init,ins,rf⟩ := all z hz
  have eq : scale ℓ (word ℓ 1296 8) (word ℓ 1304 1 == 1) f z = some g := by unfold scale; simpa [flag] using hg
  rw [eq]
  exact ⟨s,g,by rw [Exec.fp,hx]; exact at',rf,s,init,ins,.refl⟩

/-- **A column's scale.** -/
theorem column_read (four : 4 ≤ t.2.val/32) (hs : s < 4) (hq : q < 4) (he : e < 32) (at_ : Cells.Event v t ((sheet s).store+q) i k)
    (tile : mine ℓ t.1 (site v t i).1 (site v t i).2 = (r,n)) (row : 128*r < M ℓ) (col : 128*n+32*s+e < N ℓ) :
    ∃ x y, (∃ j < k, ∃ ev, G.ev x = .own t (t,j) 0 ev) ∧ ((v.run t).st k).regs (colScale e) = some y ∧ G.rv x = .num y ∧
      ∀ z < 4, Supplied G x z (scale ℓ (word ℓ 1296 8) (word ℓ 1304 1 == 1) (128*n+32*s+e) z) := by
  have w := Full.out F
  have role := Cells.epilogue h four
  have follow := follows_vec F t
  have range : ∀ s < 4, 1386 ≤ (sheet s).store ∧ (sheet s).store+3 ≤ 1825 := by decide
  have here := range s hs
  cases yes : vec ℓ with
  | false =>
    rw [yes] at follow
    by_cases last : e = 31
    · subst last
      obtain ⟨x,y,⟨j,lt,fp,hx⟩,reg,rest⟩ := single_read F four at_ (by omega) (by omega) yes (128*n+32*s+31)
      exact ⟨x,y,⟨j,lt,_,hx⟩,reg,rest⟩
    have ok := List.all_eq_true.mp moved (30-e) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨j,before,en,at',-,keep⟩ := entered_by F follow at_ role ok.2 (by omega) (by omega) (by change 1130 < _; omega)
    have pc : ((v.run t).st j).pc = 1355+(30-e) := by simpa using en
    obtain ⟨x,y,⟨j',lt,fp,hx⟩,reg,rest⟩ := single_read F four at' (by omega) (by omega) yes (128*n+32*s+e)
    have name : colScale e = 1097+(30-e) := by unfold colScale; rw [ite_eq_right last]; omega
    refine ⟨x,y,⟨j',lt.trans before,_,hx⟩,?_,rest⟩
    rw [name,keep _ (List.mem_singleton_self _)]
    exact w.alu (t := t) (k := j) (by have := at_.live; omega) (by rw [pc]; exact ok.1) (xs := [y]) (by simp [TState.val,reg])
  | true =>
    rw [yes] at follow
    have hj : e/4 < 8 := by omega
    have hm : e%4 < 4 := Nat.mod_lt _ (by decide)
    have cut : 4*(e/4)+e%4 = e := by omega
    have ok := List.all_eq_true.mp (List.all_eq_true.mp many_kept s (List.mem_range.mpr hs)) (e/4) (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    have low : ∀ s < 4, 1386 ≤ rowLoads s ∧ rowLoads s+8 ≤ (sheet s).store ∧ ∀ j < 8, rowLoads s+j ∈ loads := by decide
    have low := low s hs
    obtain ⟨j,before,en,at',-,keep⟩ := entered_by F follow at_ role ok.2 (by omega) (by omega) (by change 1130 < _; omega)
    have pc : ((v.run t).st j).pc = rowLoads s+e/4 := by simpa using en
    have live : j < (runs t).length := before.trans at_.live
    obtain ⟨x,y,z,hx,loaded,reg⟩ := shared_load F hs hj hm live pc
    rw [cut] at hx reg
    -- the lane that stored it, in the same visit
    have lap := visit_laps role at'.visit live.le
    obtain ⟨-,many,small,first⟩ := (load_stage (vec ℓ) _ (by rw [pc]; exact low.2.2 _ hj)).2 (w.turned live).1
    have count := (w.turned live).2
    rw [lap] at count
    let f := 32*s+e
    have hf : f < 128 := by omega
    obtain ⟨x₀,m,st,lap₀,less,num,hx₀,small₀,copies⟩ := column_stored F four at'.visit live (by omega) yes tile hf row
      (by omega) hx
    have rd : G.Reads x := by rw [Exec.Reads,Exec.acc?,hx]; rfl
    have wr : ¬G.Writes x := by simp [Exec.Writes,Exec.acc?,hx,Op.mapR,Op.writes]
    have fpx : G.fp x = bytes t.1 (33280+4*f) 4 := by rw [Exec.fp,hx]; rfl
    have fp₀ : G.fp x₀ = bytes t.1 (33280+4*f) 4 := by rw [Exec.fp,hx₀]; rfl
    have wv : G.wv x₀ = .num num := by simp [Exec.wv,Exec.acc?,hx₀,Op.mapR]
    have four' : 4 ≤ (Output.seat h t.1 f hf).2.val/32 := by change 4 ≤ (128+f)/32; omega
    have quiet (m : Nat) (at_ : ((v.run t).st m).pc ∈ loads) : ¬Hit runs t.1 (Crews.name false) t m := not_hit v (load_stage true _ at_).1
    have rf (l : Loc) (hl : G.In x l) : G.rf x₀ l x := by
      have mem : l ∈ bytes t.1 (33280+4*f) 4 := by rw [Exec.In,fpx] at hl; exact hl
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
      have hz := List.mem_range.mp hz
      refine staged_from F st (by rw [Exec.In,fp₀]; exact mem) (by omega) (by omega) rd hl (by rintro ⟨_,_,no⟩; rw [hx] at no; cases no)
        (by rintro ⟨_,_,_,_,_,no⟩; rw [hx] at no; cases no) wr ?_ fun {e i' off' n'} se later => ?_
      · exact v.admitted.base_cause (direct v four' four rfl hx₀ hx (not_hit v (by rw [st.pc]; decide)) (by rw [Exec.tcgen05,hx₀])
          (by rw [Exec.tcgen05,hx]) less) (by simp [Exec.proxy,hx₀]) (by simp [Exec.proxy,hx])
      obtain ⟨_,_,he'⟩ := se.ev
      have more := (w.turned se.live).2
      have step : used runs t j < used runs (Output.seat h t.1 f hf) i' := by
        rw [lap₀] at later
        have := Nat.mul_le_mul_left (uses (vec ℓ)) (show i+1 ≤ laps v (Output.seat h t.1 f hf) i' from later)
        rw [Nat.mul_succ] at this
        change used runs t j < turn runs _ _ _ _
        change turn runs _ _ _ _ = _ at more count
        change turn runs _ _ _ _ < _
        omega
      exact v.admitted.base_cause (direct v four four' rfl hx he' (quiet j (by rw [pc]; exact low.2.2 _ hj)) (by rw [Exec.tcgen05,hx])
        (by rw [Exec.tcgen05,he']) step) (by simp [Exec.proxy,hx]) (by simp [Exec.proxy,he'])
    obtain ⟨num',hn⟩ : ∃ num', G.rv x = .num num' := by
      refine (v.admitted.wf.rv_wf x rd).number fun w' l' rf' => ?_
      obtain rfl := v.admitted.wf.rf_unique _ _ _ _ rf' (rf l' (v.admitted.wf.rf_wf _ _ _ rf').2.2.2)
      rw [wv]; rfl
    have eq : y = .num num' := by rw [← hn]; simp [Exec.rv,Exec.acc?,hx,Op.rv?]
    subst eq
    have lim : num' < 2^32 := by
      have lim := v.admitted.rv_num_lt rd hn
      have ⟨_,_,_,_,_,_,_,space,_⟩ := v.index.part.events
      rw [fpx,space] at lim
      exact lim
    have same : z = num' := by
      simp only [Loaded] at loaded
      rw [loaded]; exact Nat.mod_eq_of_lt lim
    subst same
    refine ⟨x,z,⟨j,before,_,hx⟩,?_,hn,fun b hb => ?_⟩
    · rw [keep _ (List.mem_map.mpr ⟨e%4,List.mem_range.mpr hm,by rw [cut]⟩)]
      exact reg
    obtain ⟨g,hg,s',init,ins,copy⟩ := copies b hb
    have at₀ : (G.fp x)[b]? = some (octet t.1 (33280+4*f+b)) := by
      rw [fpx,Gemm.bytes,Dynamic.bytes,List.getElem?_map,List.getElem?_range hb]; rfl
    have eq : scale ℓ (word ℓ 1296 8) (word ℓ 1304 1 == 1) (128*n+32*s+e) b = some g := by
      have flag : (word ℓ 1304 1 == 1) = true := yes
      unfold scale
      rw [flag,ite_eq_left rfl,← hg]
      congr 1; omega
    rw [eq]
    exact ⟨x₀,_,at₀,rf _ (List.mem_of_getElem? at₀),s',init,ins,.single copy⟩

/-- **What a thread multiplies by is what the launch gives.** -/
theorem scales : ScalesOf v := by
  intro t i k s q e r n st x four hs hq he at_ ev tiled row col
  have range : ∀ s < 4, 1386 ≤ (sheet s).store ∧ (sheet s).store+3 ≤ 1825 := by decide
  have here := range s hs
  have tile := tiled t rfl four
  obtain ⟨a,y,⟨j,lt,fp,ha⟩,ry,va,sa⟩ := row_read F four at_ (by omega) (by omega) tile row
  obtain ⟨b,z,⟨j',lt',_,hb⟩,rz,vb,sb⟩ := column_read F four hs hq he at_ tile (by omega) col
  exact ⟨a,b,y,z,.inl (v.index.part.events.order ha ev (.inl lt)),.inl (v.index.part.events.order hb ev (.inl lt')),va,vb,ry,rz,sa,sb⟩

end Lachesis.Gemm.Result
