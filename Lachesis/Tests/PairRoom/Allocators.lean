import Tests.PairRoom.Order

/-!
# What the third request can read

The first two grants fill the pair's word. After them it changes only by
the two frees, one CTA's half each. In a serial execution the third
request reads one of these states, and none has room for it.
-/

namespace Lachesis.PairRoom.Sample

variable {test : Sample}

open Front

variable {t : Fin 4} {i k j : Nat} {runs : Fin 4 → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin 4) Nat Nat Loc) E} {rk : E → Nat}

/-- Who writes the pair's word: records 2 and 3 of thread 0, the first two grants; and past the second barrier the third
request and the two frees. -/
private inductive Writes (t : Fin 4) (i : Nat) (x : Ev Loc) : Prop
  | grant {b v} (fits : (Cond.room 8).eval v = some true → v.fits b 8) (eq : x = grant b v)
      (site : t = 0 ∧ (i = 2 ∨ i = 3) ∨ t = 1 ∧ i = 4)
  | free {c v} (small : c < 2) (eq : x = free c (256 * c) v) (site : i = 6 ∧ second t = 4)

private theorem writes_at (hr : test.core.Runs runs) {fp op}
    (he : ownAt runs t i k j = some (.acc ⟨fp,op⟩)) (hit : word ∈ fp) (write : op.writes) :
    k = 2 ∧ j = 0 ∧ Writes t i (.acc ⟨fp,op⟩) := by
  obtain ⟨l,r,line,es,mem⟩ := recorded hr he (List.any_eq_true.mpr ⟨_,hit,write⟩)
  have bound := (show ∀ t : Fin 4, (test.script t).length ≤ 10 by cases test <;> native_decide) t
  have small : i < 10 := (List.getElem?_eq_some_iff.mp line).1.trans_le bound
  cases l with
  | arrive | wait =>
    obtain ⟨_,h⟩ := es
    simp [h,arrives,waits] at mem
    obtain ⟨_,_,rfl,_⟩ := mem
    simp at hit
  | alloc =>
    rw [Events] at es
    split at es
    · rename_i even
      obtain ⟨_,_,fits,h⟩ := es
      have sites : ∀ t : Fin 4, ∀ i : Fin 10, t.val / 2 = 0 →
          ((test.script t)[i.val]?).any (fun | .alloc _ => true | _ => false) →
          (t = 0 ∧ (i.val = 2 ∨ i.val = 3) ∨ t = 1 ∧ i.val = 4) := by cases test <;> native_decide
      simp only [h,List.mem_singleton,Prod.mk.injEq,true_and] at mem
      exact ⟨mem.1,mem.2.1,.grant fits mem.2.2 (sites t ⟨i,small⟩ even (by simp [line]))⟩
    · simp [es] at mem
  | free a =>
    obtain ⟨_,h⟩ := es
    have sites : ∀ t : Fin 4, ∀ i : Fin 10, ((test.script t)[i.val]?).all
        (fun | .free a => a == 256 * (t.val / 2) && i.val == 6 && second t == 4 | _ => true) := by cases test <;> native_decide
    have site := sites t ⟨i,small⟩
    simp only [line,Option.all_some,Bool.and_eq_true,beq_iff_eq] at site
    obtain ⟨⟨rfl,rfl⟩,late⟩ := site
    simp only [h,List.mem_singleton,Prod.mk.injEq,true_and] at mem
    exact ⟨mem.1,mem.2.1,.free (by omega) mem.2.2 ⟨rfl,late⟩⟩
  | exit => simp [show watched r = [] from es] at mem

private theorem request_at (hr : test.core.Runs runs) (hc : Issued runs)
    {dst} (line : (test.script t)[i]? = some (.alloc dst)) (even : t.val/2 = 0) (lt : i < third t) :
    ∃ b v, ownAt runs t i 2 0 = some (grant b v) := by
  obtain ⟨r,at_,es⟩ := reach hr hc line lt
  rw [Events,ite_eq_left even] at es
  obtain ⟨b,v,_,h⟩ := es
  exact ⟨b,v,((at_position at_).mp (by simp [h])).1⟩

/-- An update of the word reads the last write ranked before it. -/
private theorem latest (ha : G.Admitted) (hs : Gen.Seq G rk) {e : E} {q u read v}
    (ev : G.ev e = .own t q k (.acc ⟨[word],.rmw .weak u read v⟩)) :
    ∃ w, G.Writes w ∧ G.In w word ∧ rk w < rk e ∧ (∀ z, G.Writes z → G.In z word → rk z < rk e → rk z ≤ rk w) ∧
      (G.fp w = [word] → (G.wv w).obj → v = G.wv w) := by
  have hr : G.Reads e := by simp [Exec.Reads,Exec.acc?,Op.reads,ev]
  have fp : G.fp e = [word] := by simp [Exec.fp,Ev.fp,ev]
  obtain ⟨w,rf⟩ := ha.wf.rf_total e word hr (by simp [Exec.In,fp])
  obtain ⟨_,_,_,hw,hit,prior,last⟩ := (hs.rf _ _ _).1 rf
  refine ⟨w,hw,hit,prior,last,fun h obj => ?_⟩
  have read := ha.rv_eq hr (fun l hl => by simp [Exec.In,fp] at hl; exact hl ▸ rf) (h.trans fp.symm) (.inl ⟨obj,by simp [fp]⟩)
  simpa [Exec.rv,Exec.acc?,ev,Op.rv?] using read

/-- **No serial execution grants the third request.** -/
theorem impossible (hr : test.core.Runs runs) (hx : test.core.Executes runs G) (hs : Gen.Seq G rk) (hc : Issued runs) : False := by
  have ha := Gen.admitted hx hs
  obtain ⟨name,inj,cov,hn,ro,_⟩ := id hx
  have event {t i} (line : (test.script t)[i]? = some (.alloc (if i = 4 then 1028 else 1024))) (even : t.val/2 = 0) (lt : i < third t) :
      ∃ e b v, name e = .own t i 2 0 ∧ G.ev e = .own t (t,i) 2 (grant b v) := by
    obtain ⟨b,v,pos⟩ := request_at hr hc line even lt
    obtain ⟨e,he⟩ := cov (.own t i 2 0) (by simp [Prog.evAt,pos])
    exact ⟨e,b,v,he,Prog.ev_own hn he pos⟩
  obtain ⟨a,p,va,na,ea⟩ := event (t := 0) (i := 2) rfl rfl (by decide)
  obtain ⟨b,p',vb,nb,eb⟩ := event (t := 0) (i := 3) rfl rfl (by decide)
  obtain ⟨d,_,_,nd,ed⟩ := event (t := 1) (i := 4) rfl rfl (by decide)
  have wrote {e t q x} (ev : G.ev e = .own t q 2 x) (h : ∃ u r v, x = .acc ⟨[word],.rmw .weak u r v⟩) :
      G.Writes e ∧ G.In e word ∧ G.fp e = [word] := by
    obtain ⟨_,_,_,rfl⟩ := h
    simp [Exec.Writes,Exec.acc?,Op.writes,Exec.In,Exec.fp,Ev.fp,ev]
  have wa := wrote ea ⟨_,_,_,rfl⟩
  have wb := wrote eb ⟨_,_,_,rfl⟩
  have wd := wrote ed ⟨_,_,_,rfl⟩
  -- every write is the initial one, `a`, `b`, or after `b`
  have site (w : E) (hw : G.Writes w) (hit : G.In w word) :
      (G.ev w = .init word fresh ∧ rk w < rk a) ∨ w = a ∨ w = b ∨
        rk b < rk w ∧ ∃ t i x, G.ev w = .own t (t,i) 2 x ∧ Writes t i x := by
    rcases Prog.name_cases hn (no_unit hr) w with ⟨l,n,e⟩ | ⟨t,i,k,j,x,n,h,e⟩
    · simp [Exec.In,Exec.fp,e] at hit
      subst l
      exact .inl ⟨e,hs.init w a ⟨_,_,e⟩ ⟨word,by simp [Exec.In,Exec.fp,e],wa.2.1⟩ (by rintro rfl; rw [na] at n; cases n)⟩
    cases x with
    | acc access =>
      obtain ⟨rfl,rfl,site⟩ := writes_at hr h (by simpa [Exec.In,Exec.fp,Ev.fp,e] using hit)
        (by simpa [Exec.Writes,Exec.acc?,e] using hw)
      have late (h : second t + 1 < i) : rk b < rk w ∧ ∃ t i x, G.ev w = .own t (t,i) 2 x ∧ Writes t i x :=
        ⟨through_barrier hr hc hx hs eb e h,t,i,_,e,site⟩
      cases id site with
      | grant _ _ at_ =>
        rcases at_ with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩
        · exact .inr (.inl (inj (n.trans na.symm)))
        · exact .inr (.inr (.inl (inj (n.trans nb.symm))))
        · exact .inr (.inr (.inr (late (by decide))))
      | free _ _ at_ => exact .inr (.inr (.inr (late (by omega))))
    | _ => simp [Exec.Writes,Exec.acc?,e] at hw
  have ab : rk a < rk b := hs.po _ _ (Prog.po_own ro ea eb (.inl (by decide)))
  have room {e t i b v} (ev : G.ev e = .own t (t,i) 2 (grant b v)) : (Cond.room 8).eval v = some true := by
    simpa [Op.answers] using ha.waitsSatisfied _ _ (Exec.acc_own ev) rfl
  have fits {e t i b v} (ev : G.ev e = .own t (t,i) 2 (grant b v)) : v.fits b 8 := by
    obtain ⟨_,_,eq,_,pos⟩ := Prog.own_name hn ev
    cases eq
    have h := (writes_at hr pos (.head _) rfl).2.2
    cases h with
    | grant fits eq _ => cases eq; exact fits (room ev)
    | free _ eq _ => cases eq
  have value {e t q u r v} (ev : G.ev e = .own t q 2 (.acc ⟨[word],.rmw .weak u r v⟩)) : G.wv e = (u.eval v).getD v := by
    simp [Exec.wv,Exec.acc?,ev]
  -- the first grant reads the initial state, the second what the first left
  obtain rfl : va = fresh := by
    obtain ⟨w,hw,hit,lt,_,read⟩ := latest ha hs ea
    rcases site w hw hit with ⟨e,_⟩ | rfl | rfl | ⟨h,_⟩ <;> try omega
    simpa [Exec.wv,e] using read (by simp [Exec.fp,e]) (by simp [Exec.wv,e]; rfl)
  have la : G.wv a = once p := value ea
  obtain rfl : vb = once p := by
    obtain ⟨w,hw,hit,lt,last,read⟩ := latest ha hs eb
    have after := last a wa.1 wa.2.1 ab
    rcases site w hw hit with ⟨_,h⟩ | rfl | rfl | ⟨h,_⟩ <;> try omega
    exact (read wa.2.2 (by rw [la]; rfl)).trans la
  have lb : G.wv b ∈ shut := value eb ▸ second_grant (fits ea) (fits eb)
  have fp (w : E) (hw : G.Writes w) (hit : G.In w word) : G.fp w = [word] := by
    rcases site w hw hit with ⟨e,_⟩ | rfl | rfl | ⟨_,_,_,_,e,s⟩
    · simp [Exec.fp,e]
    · exact wa.2.2
    · exact wb.2.2
    · cases s <;> subst_vars <;> exact (wrote e ⟨_,_,_,rfl⟩).2.2
  -- from the second grant on, the word stays shut
  have next {e t i u r v} (ev : G.ev e = .own t (t,i) 2 (.acc ⟨[word],.rmw .weak u r v⟩)) (late : rk b < rk e)
      (ih : ∀ w, G.Writes w → G.In w word → rk w < rk e → rk b ≤ rk w → G.wv w ∈ shut) : v ∈ shut := by
    obtain ⟨w,hw,hit,lt,last,read⟩ := latest ha hs ev
    have mem := ih w hw hit lt (last b wb.1 wb.2.1 late)
    exact read (fp w hw hit) ((show ∀ v ∈ shut, v.obj by decide) _ mem) ▸ mem
  have stays : ∀ n w, rk w = n → G.Writes w → G.In w word → rk b ≤ rk w → G.wv w ∈ shut := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro w rfl hw hit le
      rcases site w hw hit with ⟨_,h⟩ | rfl | rfl | ⟨late,t,i,x,ev,s⟩
      · omega
      · omega
      · exact lb
      have ih w' (h1 : G.Writes w') h2 h3 := ih _ h3 w' rfl h1 h2
      cases s with
      | grant _ eq _ =>
        subst eq
        exact absurd ((shut_closed _ (next ev late ih)).1.symm.trans (room ev)) (by decide)
      | free small eq _ =>
        subst eq
        exact value ev ▸ (shut_closed _ (next ev late ih)).2 _ small
  have late := through_barrier hr hc hx hs eb ed (by decide)
  exact absurd ((shut_closed _ (next ed late fun w h1 h2 _ => stays _ w rfl h1 h2)).1.symm.trans (room ed)) (by decide)

end Lachesis.PairRoom.Sample
