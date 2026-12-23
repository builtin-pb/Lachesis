import Proofs.Snapshot.Fp4Gemm.StallTaken

/-! # A thread stopped at the permit's return or at the free lacks one stopped earlier

Either step may wait until the other CTA's allocator shows the same step done. The other CTA's lane 0 has done it before it
could wait there; and once done it stays done (`StallRoom.lean`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}
  {t s : Thread ℓ} {a i j k st m n q : Nat} {r : StepOut Loc} {c : Slot} {p : Spot} {e : {e // C.D e}}

theorem farewell_same (h : pair s = pair t) (q : Nat) : farewell s q = farewell t q := by unfold farewell; rw [h]

theorem tick_leave (line : q = 872 ∨ q = 881) : tick s q 2 ≤ 3 ∧ (s.2.val % 32 = 0 → tick s q 2 = 2) ∧ (t.2.val % 32 = 0 → tick t q 3 = 3) ∧ (t.2.val % 32 ≠ 0 → tick t q 2 = 3) := by
  have : q ≠ 643 := by omega
  unfold tick
  simp only [this,line,ite_true,ite_false]
  exact ⟨by split_ifs <;> omega,fun h => by simp [h],fun h => by simp [h],fun h => by simp [h]⟩

namespace Halt
variable (H : Halt C v live wins) (T : Tale v live wins)
include H T

/-- What a stopped wait for the other CTA's step lacks, unless that step is done. -/
theorem leave_behind (wait : C.At t (live t) a) (hc : (tape t (wins t))[live t]? = some c) (line : q = 872 ∨ q = 881) (spot : c.spot = farewell t q)
    {cnd : Cond} {i : Instr Nat} (call : ∀ (s : Thread ℓ) x, callAt s (farewell s q) x = i) (more : waitsMore i)
    (shape : ∀ (s : Thread ℓ) {σ z : State} {r : StepOut Loc}, z.fault = false → Took ((ℓ.prog program).env s) σ i r z →
      ∃ x mt w S, ∃ blk : Bool, (∀ y, Ev.acc y ∈ S → y.op.blocks = false) ∧ S ≠ [] ∧
        r.own = syncEvs ((ℓ.prog program).env s) σ x false mt ++ ((if s.2.val % 32 = 0 then [S] else []) ++ if blk then [peek (other s) cnd w] else []))
    (done : ∀ (s : Thread ℓ) {m : Nat} {r : StepOut Loc} {e : {e // C.D e}}, s.2.val = 0 → Row T s (farewell s q) m r → ((v.run s).st (m+1)).fault = false →
      v.name e = .own s m 2 0 → ∀ {b : C.E} {st : Nat} {y : Val}, C.X.WaitsAt C.D b →
        C.X.ev b = .own t (t,live t) st (.acc ⟨[.alloc s.1.val],.read .weak (.wait cnd) y⟩) → False) :
    C.Joining t (live t) ∨ Lacks C wins t c.spot a := by
  obtain ⟨c',r,hc',op,row,blocks,_,run⟩ := H.here T wait.waiting
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have lines (s : Thread ℓ) : (farewell s q).pc ∈ tensorLines := by rcases line with rfl | rfl <;> simp [farewell,tensorLines]
  have zero := ((steps_iff (t := t) (win := wins t) (p := c.spot) (by rw [spot]; exact lines t)).mp ⟨c,List.mem_of_getElem? hc,op,rfl⟩).1
  rw [spot,call] at run
  have good := (heads more run (H.clean le_rfl) blocks).1
  obtain ⟨x,mt,w,S,blk,quiet,_,own⟩ := shape t good run
  rcases H.held_at wait row own with join | ⟨b,k,j,y,pause,pos,rfl,part,test⟩
  · exact .inl join
  right
  have here : y = ⟨[.alloc (other t)],.read .weak (.wait cnd) w⟩ ∧ (if t.2.val % 32 = 0 then k = 1 else k = 0) := by
    by_cases lane : t.2.val % 32 = 0
    · rw [ite_eq_left lane] at part ⊢
      cases blk <;> rcases k with _|_|k <;> simp at part
      · rw [quiet y (List.mem_of_getElem? part)] at test; cases test
      · rw [quiet y (List.mem_of_getElem? part)] at test; cases test
      · rcases j with _|j <;> simp [peek] at part; exact ⟨part.symm,rfl⟩
    · rw [ite_eq_right lane] at part ⊢
      cases blk <;> rcases k with _|k <;> simp at part
      rcases j with _|j <;> simp [peek] at part; exact ⟨part.symm,rfl⟩
  obtain ⟨rfl,where'⟩ := here
  obtain ⟨_,_,evb⟩ := C.current pause pos
  have evb := Prog.ev_own (x := .acc ⟨[.alloc (other t)],.read .weak (.wait cnd) w⟩) C.index.atName pos (by
    rw [ownAt,row,Option.bind_some,own]; simpa [syncEvs] using part)
  obtain ⟨s,ps,rs,ls,zs⟩ := H.host.lane0 t (1 - rank t) (by have := rank_lt t; omega)
  have home : s.1.val = other t := by have := own_eq s; unfold other; omega
  have made : Made s (wins s) (farewell s q) := (steps_iff (lines s)).mpr ⟨zs,by rcases line with rfl | rfl <;> simp⟩
  have key : ∃ b ∈ tapes wins s, b.spot = farewell s q ∧ C.Behind (tapes wins) s b.spot 2 := by
    refine H.late_at T (k := 2) made (fun x => by rw [call]; exact more) (fun m r R ok => ?_) (fun m r R => ?_)
    · obtain ⟨x,mt,w,S,blk,_,some',own⟩ := shape s ok (by have := R.run; rwa [call] at this)
      obtain ⟨y,S,rfl⟩ := List.exists_cons_of_ne_nil some'
      exact ⟨y,by rw [own,ite_eq_left (show s.2.val % 32 = 0 by omega)]; rfl⟩
    · rintro ⟨e,name⟩
      exact done s ls R (H.fine_at T (fun x => by rw [call]; exact more) R name) name pause (home ▸ evb)
  obtain ⟨d,mem,sd,behind⟩ := key
  refine ⟨s,d,mem,2,behind,?_⟩
  rw [sd,spot,farewell_same ps]
  refine time_same (.inl (zs.trans zero.symm)) _ ?_
  change tick s q 2 < tick t q (k+2)
  obtain ⟨_,two,three,three'⟩ := tick_leave (s := s) (t := t) line
  rw [two (by omega)]
  split at where'
  · rename_i lane; subst where'; rw [three lane]; decide
  · rename_i lane; subst where'; rw [three' lane]; decide

theorem quit_edit (lane : s.2.val = 0) (R : Row T s (farewell s 872) m r) (good : ((v.run s).st (m+1)).fault = false) (name : v.name e = .own s m 2 0) :
    Edits C.H s.1.val e ∧ ∃ w, C.H.ev e = .own s (s,m) 2 (.acc ⟨[.alloc s.1.val],.rmw .weak .relinquish none w⟩) := by
  obtain ⟨mt,x,w,blk,shape⟩ := H.host.quit good R.run
  have ev := v.index.own name R.row (v := .acc ⟨[.alloc s.1.val],.rmw .weak .relinquish none x⟩) (by rw [shape,ite_eq_left (by omega)]; rfl)
  exact ⟨⟨by rw [Exec.Writes,Exec.acc?,ev]; rfl,by simp [Exec.IsInit,ev],by rw [Exec.In,Exec.fp,ev]; exact List.mem_singleton.2 rfl⟩,x,ev⟩

theorem free_edit (lane : s.2.val = 0) (R : Row T s (farewell s 881) m r) (good : ((v.run s).st (m+1)).fault = false) (name : v.name e = .own s m 2 0) :
    Edits C.H s.1.val e ∧ ∃ w, C.H.ev e = .own s (s,m) 2 (.acc ⟨[.alloc s.1.val],.rmw .weak (.dealloc 0 16) none w⟩) := by
  obtain ⟨mt,x,x',w,cells,blk,shape,_⟩ := H.host.free good R.run
  have ev := v.index.own name R.row (v := .acc ⟨[.alloc s.1.val],.rmw .weak (.dealloc 0 16) none x⟩) (by rw [shape,ite_eq_left (by omega)]; rfl)
  exact ⟨⟨by rw [Exec.Writes,Exec.acc?,ev]; rfl,by simp [Exec.IsInit,ev],by rw [Exec.In,Exec.fp,ev]; exact List.mem_singleton.2 rfl⟩,x,ev⟩

theorem quit_behind (wait : C.At t (live t) a) (hc : (tape t (wins t))[live t]? = some c) (spot : c.spot = farewell t 872) :
    C.Joining t (live t) ∨ Lacks C wins t c.spot a := by
  refine H.leave_behind T wait hc (.inl rfl) spot (cnd := .relinquished) (i := .relinquish) (fun _ _ => rfl) rfl (fun s σ z r good run => ?_)
    fun s m r e lane R good name b st y pause evb => ?_
  · obtain ⟨mt,x,w,blk,rfl⟩ := H.host.quit good run
    exact ⟨0,mt,w,[.acc ⟨[.alloc s.1.val],.rmw .weak .relinquish none x⟩],blk,by simp [Op.blocks],by simp,rfl⟩
  · obtain ⟨ed,w,ev⟩ := H.quit_edit T lane R good name
    obtain ⟨z,O,_,base⟩ := word_object H T s.1.val
    obtain ⟨s',value⟩ := left_by H T O base ed (o := .relinquish) (by rw [Exec.upd?,Exec.acc?,ev]; rfl)
    refine answered H T pause evb ed (P := fun s => s.cap = 0) ⟨_,value,rfl⟩ (fun o made s zero => (kept_cap made s zero).imp fun _ h => ⟨h.1,h.2.1⟩)
      (fun s zero => by simp [Cond.eval,zero])

theorem free_behind (wait : C.At t (live t) a) (hc : (tape t (wins t))[live t]? = some c) (spot : c.spot = farewell t 881) :
    C.Joining t (live t) ∨ Lacks C wins t c.spot a := by
  refine H.leave_behind T wait hc (.inr rfl) spot (cnd := .freed 0 16) (i := .dealloc (.imm 0) (.imm 512)) (fun _ _ => rfl) rfl (fun s σ z r good run => ?_)
    fun s m r e lane R good name b st y pause evb => ?_
  · obtain ⟨mt,x,x',w,cells,blk,rfl,_⟩ := H.host.free good run
    exact ⟨_,mt,w,[.acc ⟨[.alloc s.1.val],.rmw .weak (.dealloc 0 16) none x⟩,.acc ⟨cells,.rmw .weak (.dealloc 0 16) none x'⟩],blk,by
      intro y hy; simp at hy; rcases hy with rfl | rfl <;> rfl,by simp,rfl⟩
  · obtain ⟨ed,w,ev⟩ := H.free_edit T lane R good name
    /- The permit was given back before. -/
    obtain ⟨m₁,r₁,less,R₁⟩ := R.before ((steps_iff (t := s) (win := wins s) (p := farewell s 872) (by simp [farewell,tensorLines])).mpr
      ⟨by simp [kind,lane],.inr (.inl rfl)⟩) (by rw [Spot.lt_def]; simp [farewell])
    have lt := less.trans_le R.le
    obtain ⟨mt₁,x₁,w₁,blk₁,shape₁⟩ := H.host.quit (T.clean lt) R₁.run
    obtain ⟨q₁,hq₁⟩ := H.event lt (k := 2) (j := 0) (by rw [ownAt,R₁.row,Option.bind_some,shape₁,ite_eq_left (by omega)]; rfl)
    obtain ⟨eq',_,evq⟩ := H.quit_edit T lane R₁ (T.clean lt) hq₁
    obtain ⟨z,O,_,base⟩ := word_object H T s.1.val
    obtain ⟨s₀,left⟩ := left_by H T O base eq' (o := .relinquish) (by rw [Exec.upd?,Exec.acc?,evq]; rfl)
    obtain ⟨s₁,at₁,cap⟩ := onward H T O (.inr eq') (P := fun s => s.cap = 0) ⟨_,left,rfl⟩ (fun o made s zero => (kept_cap made s zero).imp fun _ h => ⟨h.1,h.2.1⟩)
      (.inr ed) (.inr (edit_after H T O eq' ed (v.index.part.events.order evq ev (.inl less)) fun same => by rw [same] at ev; simpa using evq.symm.trans ev))
    obtain ⟨s₂,value⟩ := left_by H T O base ed (o := .dealloc 0 16) (by rw [Exec.upd?,Exec.acc?,ev]; rfl)
    refine answered H T pause evb ed (P := fun s => s.cap = 0 ∧ s.holds 0 16 = false) ⟨s₁,at₁,cap,?_⟩
      (fun o made s ⟨zero,no⟩ => (kept_cap made s zero).imp fun _ h => ⟨h.1,h.2.1,h.2.2 no⟩) (fun s ⟨_,no⟩ => by simp [Cond.eval,no])
    rw [at₁] at value
    by_cases held : s₂.holds 0 16
    · obtain rfl : s₁ = {s₂ with sizes := s₂.sizes.set 0 0} := by simpa [Upd.eval,held] using value
      simp only [TmemState.holds]
      cases s₂.sizes <;> simp
    · obtain rfl : s₁ = s₂ := by simpa [Upd.eval,held] using value
      simpa using held

end Halt
end Lachesis.Fp4
