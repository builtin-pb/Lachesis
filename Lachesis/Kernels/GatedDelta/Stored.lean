import Kernels.GatedDelta.Flows
import Kernels.GatedDelta.Heap
import Proofs.Kit.Realizable.Admission

/-! # What is stored is a number

A copy stores what it has read. What it reads is there from the launch, or has been stored before it: along what precedes
what, each stored value is a number. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Protocol Paths Ledger
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' : Thread k} {i i' n n' : Nat} {e e' x y : H.E} {l : Loc} {c c' : Cue} {u u' : Use}

theorem mild_usual' {R : Type} {p : Perf} {op : _root_.Lachesis.Op R p} (m : mild op = true) (r : op.reads = false) : GatedDelta.usual op = true := by
  cases op with
  | rmw => cases r
  | read s u => cases r
  | write s => cases s <;> first | rfl | cases m
  | copy => rfl
  | _ => cases m

theorem mild_usual {R : Type} {f : Empty → R} {p : Perf} {op : _root_.Lachesis.Op Empty p} (m : mild op = true) (r : (op.mapR f).reads = false) : GatedDelta.usual (op.mapR f) = true :=
  mild_usual' (by cases op with
    | copy q => exact q.elim
    | read s u v => cases s <;> cases u <;> first | rfl | cases m
    | write s v => cases s <;> first | rfl | cases m
    | rmw s u b v => cases r
    | _ => cases m) r

/-- A copy's source is a read of its own unit. -/
theorem History.copied {s q : H.E} {fp : List Loc} (ev : H.X.ev e = .unit s ⟨fp,.copy q⟩) : ∃ s' fp' o v, H.X.ev q = .unit s' ⟨fp',.read .weak (.feed o) v⟩ ∧ H.X.SameUnit q e := by
  obtain ⟨t,i,u,j,r,b',hne,hr,hb,hs,hc⟩ := Prog.unit_name (Protocol.names H) ev
  obtain ⟨n,hq,hb'⟩ : ∃ n, Protocol.name H q = .unit t i u n ∧ b'.op = .copy n := by
    obtain ⟨fp',op'⟩ := b'
    have := (Access.mk.inj hc).2
    cases op' <;> simp [Op.mapR] at this
    exact ⟨_,this,rfl⟩
  have T := H.st_tape t
  obtain ⟨us,hu,hj⟩ := Option.bind_eq_some_iff.mp hb
  have hv : Valid (env k d t) (H.st t i) r (H.st t (i+1)) := (T.next hr).resolve_right fun hf => by
    have := (hf.of_set (T.fetch H.setup hr) (srcs_some (fun x => T.some_ H.setup hr (x := x)) (e := env k d t))).1
    rw [this] at hu; cases hu
  obtain ⟨fp',o,v,h⟩ := (Realizable.closed (rs := [r]) ⟨_,hv,rfl⟩ r (List.mem_singleton_self _)).2 us (List.mem_of_getElem? hu) j b'.fp n (by rw [hj,← hb'])
  have hv := Protocol.names H q
  rw [hq,Prog.evAt] at hv
  simp only [hr,Option.bind_some,hu,h,Option.map_some,Option.some.injEq] at hv
  cases evq : H.X.ev q <;> rw [evq] at hv <;> simp only [Event.mapE,reduceCtorEq,Event.unit.injEq] at hv
  next s' a =>
  obtain ⟨fp₁,op⟩ := a
  obtain ⟨e1,e2⟩ := hv
  obtain ⟨e2,e3⟩ := Access.mk.inj e2
  obtain rfl : s' = s := Protocol.name_inj H (e1.symm.trans hs.symm)
  refine ⟨s',fp₁,o,v,?_,s',by simp [Exec.issueOf,evq],by simp [Exec.issueOf,ev]⟩
  cases op <;> simp [Op.mapR] at e3
  obtain ⟨rfl,rfl,rfl⟩ := e3
  rfl

namespace Scene.Books

/-- **What an ordinary access stores is a number.** -/
theorem stored (K : σ.Books) (hσ : σ.lines = scriptOf) (he : (k.prog d).Executes H.runs H.X) (e : H.E) :
    (∃ op ∈ H.X.acc? e, GatedDelta.usual op.2 = true) → H.X.Writes e → ∃ n, H.X.wv e = .num n := by
  have s := H.setup
  have kept := walks_kept s
  refine before_induction H.ok H.graph.finite_noninitial (P := fun e => (∃ op ∈ H.X.acc? e, GatedDelta.usual op.2 = true) → H.X.Writes e → ∃ n, H.X.wv e = .num n) (fun e ih us wr => ?_) e
  obtain ⟨op,hop,us⟩ := us
  have hop := Option.mem_def.mp hop
  cases ev : H.X.ev e with
  | init => simp [Exec.acc?,ev] at hop
  | own t q p z =>
    cases z with
    | acc a =>
      obtain ⟨fp,op'⟩ := a
      simp only [Exec.acc?,ev,Option.some.injEq] at hop; subst hop
      cases op' with
      | write s v => exact ⟨v,by simp [Exec.wv,Exec.acc?,ev,Op.mapR]⟩
      | fresh => simp [Op.mapR,GatedDelta.usual] at us
      | read => simp [Exec.Writes,Exec.acc?,ev,Op.mapR,Op.writes] at wr
      | rmw => simp [Op.mapR,GatedDelta.usual] at us
      | nc => simp [Op.mapR,GatedDelta.usual] at us
    | _ => simp [Exec.acc?,ev] at hop
  | unit s₀ a =>
    obtain ⟨fp,op'⟩ := a
    simp only [Exec.acc?,ev,Option.some.injEq] at hop; subst hop
    cases op' with
    | write s v => exact ⟨v,by simp [Exec.wv,Exec.acc?,ev]⟩
    | read => simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr
    | rmw => simp [GatedDelta.usual] at us
    | copy q =>
      obtain ⟨s',fp',o,v,evq,same⟩ := History.copied ev
      have rd : H.X.Reads q := by simp [Exec.Reads,Exec.acc?,evq,Op.reads]
      have nw : ¬H.X.Writes q := by simp [Exec.Writes,Exec.acc?,evq,Op.writes]
      have iq : ¬H.X.IsInit q := by rintro ⟨_,_,h⟩; rw [evq] at h; cases h
      have wv : H.X.wv e = H.X.rv q := by simp [Exec.wv,Exec.acc?,ev]
      rw [wv]
      refine (H.ok.wf.rv_wf q rd).number fun y l rf => ?_
      obtain ⟨wy,-,ly,lq⟩ := H.ok.wf.rf_wf _ _ _ rf
      have start (hi : H.X.IsInit y) : H.X.wv y = k.init d l := by
        obtain ⟨l',v,hv⟩ := hi
        simp only [Exec.In,Exec.fp,hv,List.mem_singleton] at ly
        subst ly
        rw [Exec.wv,hv]; exact he.initial_value hv
      have before (hi : ¬H.X.IsInit y) (us : ∃ op ∈ H.X.acc? y, GatedDelta.usual op.2 = true) : (H.X.wv y).obj = false := by
        obtain ⟨n,h⟩ := ih y (.head (.inr (.inr ⟨l,rf⟩)) (.single (.inr (.inl ⟨same,nw,wr⟩)))) hi us wy
        rw [h]; rfl
      have calm : Data l ∨ (∃ n o, l = .heap n o) ∨ ∃ i < 31, ∃ o, l = .byte (parName i) none o := by
        obtain ⟨t,i,x,hx,D⟩ := K.L.kind iq
        cases D with
        | unit ev' from_ is =>
          rw [evq] at ev'; cases ev'
          rw [Exec.In,Exec.fp,evq] at lq
          rcases is.2 with h | h
          · have c := h.2 l lq
            cases l with
            | byte v p o =>
              rcases p with _ | ⟨_,_ | _⟩
              · obtain ⟨-,i,hi,rfl⟩ := c; exact .inr (.inr ⟨i,hi,o,rfl⟩)
              · exact .inl c
              · exact c.elim
            | cell => exact .inl trivial
            | _ => exact c.elim
          · exact .inr (.inl (h.heap lq))
        | test tick hn => obtain ⟨_,ev'⟩ := (hx.record tick).test hn; rw [evq] at ev'; cases ev'
        | @mark op tick hn =>
          cases op with
          | wait => obtain ⟨_,ev'⟩ := (hx.record tick).wait hn; rw [evq] at ev'; cases ev'
          | arrive =>
            obtain ⟨_,_,_,v,acc,-⟩ := Protocol.Journal.happened.update (show (Halt.journal K.halt kept t.1).happened (.arrive _ _ _) q from ⟨t,i,⟨rfl,_,(hx.mark (.all he t i)).2.1,tick⟩,hn⟩)
            simp only [Exec.acc?,evq,Option.some.injEq,Sigma.mk.injEq] at acc
            obtain ⟨rfl,h⟩ := acc; cases h
        | _ => simp_all
      rcases calm with hd | ⟨a,b,rfl⟩ | ⟨j,hj,b,rfl⟩
      · rcases K.touch_or hσ hd iq (.inl rd) lq with ⟨_,_,_,_,_,U,ha⟩ | ⟨_,_,_,_,_,M,-⟩
        · obtain ⟨_,_,_,_,_,Y,hy⟩ := U.source K hσ ha rf
          have iy := (Y.tame hσ hy (.inl wy)).2.2.1
          obtain ⟨_,_,_,_,_,T,N⟩ := Y.spot
          exact before iy (T.usual (by rw [N.1,hy]; rfl))
        · exact (nw M.tame.2.2.2.1).elim
      · by_cases iy : H.X.IsInit y
        · rw [start iy]; exact heap_init ..
        have space : H.X.space (.heap a b) = .global := by rw [H.graph.space]; rfl
        obtain ⟨t,i,uy⟩ : ∃ t i, Paths.Uses H t i y := by
          rcases K.L.place kept (.all he) ly iy with c | ⟨-,u⟩ | ⟨⟨_,_,_,c⟩,-⟩ | ⟨t,⟨_,c⟩ | ⟨_,c⟩ | c | c | c | ⟨_,-,c⟩⟩
          · exact c.elim
          · exact u
          · cases c
          · cases c
          · cases c
          · cases c
          · cases c
          · obtain ⟨_,-,c⟩ := List.mem_map.1 c; cases c
          · obtain ⟨_,_,c⟩ := mb_mem.1 c; cases c
        -- what does not read is ordinary
        have ord (nr : ¬H.X.Reads y) : ∃ op ∈ H.X.acc? y, GatedDelta.usual op.2 = true := by
          cases uy with
          | @own _ a ev is => exact ⟨_,by rw [Exec.acc?,ev]; rfl,mild_usual is (by simpa [Exec.Reads,Exec.acc?,ev] using nr)⟩
          | @unit _ a _ ev _ is => exact ⟨_,by rw [Exec.acc?,ev]; rfl,mild_usual' is (by simpa [Exec.Reads,Exec.acc?,ev] using nr)⟩
        obtain ⟨x,hx,-⟩ := uy.touches ly
        by_cases hm : x ∈ [Arr.out,.pool,.work]
        swap
        · obtain ⟨j,hj,h⟩ := hx; exact (History.inputs H wy iy ly space x hm j hj h).elim
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact before iy (ord (uy.tile ly hx).1.2)
        · obtain ⟨p,x,j,f,ev,-⟩ := uy.row ly hx
          have pc := (History.stores_or ev wy ly space).resolve_right fun ⟨q,h⟩ => by cases s.same_array hx (s.work_byte t.1.isLt q.isLt h) (by decide)
          obtain ⟨v,hv⟩ := History.store_op pc ev
          rw [show H.X.wv y = .num v by simp [Exec.wv,Exec.acc?,ev,hv,Op.mapR]]; rfl
        · obtain ⟨c,q,hq⟩ : ∃ (c : Fin k.nctas) (q : Fin 4), .heap a b ∈ gl k (work k c q) 128 := ⟨t.1,uy.box ly hx⟩
          obtain ⟨_,_,-,A⟩ := (uy.map iy ly hq).resolve_right fun h => h.1 wy
          obtain ⟨n,h⟩ := A.num
          rw [h]; rfl
      · by_cases iy : H.X.IsInit y
        · rw [start iy]
          obtain ⟨v,hv⟩ : ∃ v, pars[j]? = some v := ⟨_,List.getElem?_eq_getElem (show j < pars.length from hj)⟩
          obtain ⟨-,name,-⟩ := par_shape j hj v hv
          rw [show k.init d (.byte (parName j) none b) = .num (k.arg j / 256 ^ b % 256) by
            rw [← name]; exact KLaunch.init_arg s.admits (by rw [s.params]; decide +kernel) (by rw [s.params]; exact hv) b]
          rfl
        rcases K.L.place kept (.all he) ly iy with c | ⟨⟨_,_,c⟩,-⟩ | ⟨-,-,r⟩ | ⟨t,⟨_,c⟩ | ⟨_,c⟩ | c | c | c | ⟨_,-,c⟩⟩
        · exact c.elim
        · cases c
        · exact (r wy).elim
        · cases c
        · cases c
        · cases c
        · cases c
        · obtain ⟨_,-,c⟩ := List.mem_map.1 c; simp [sm] at c
        · obtain ⟨_,_,c⟩ := mb_mem.1 c; simp [sm] at c

end Scene.Books
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Books.stored
