import Tests.PairRoom.Order

/-!
# What the third request can read

On each allocator, the first two grants fill the word. After them
only one free and the third request remain. Whichever comes first
sees the full state and whichever comes second sees its update.
-/

namespace Lachesis.PairRoom.Sample

variable {test : Sample}

open Front

variable {t : Fin 4} {i k j c : Nat} {runs : Fin 4 → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin 4) Nat Nat Loc) E} {rk : E → Nat}

private theorem writes_at (hr : test.core.Runs runs) {fp op}
    (he : ownAt runs t i k j = some (.acc ⟨fp,op⟩)) (hit : Loc.alloc c ∈ fp) (write : op.writes) :
    j = 0 ∧ ((k = 2 + c ∧ ((t = 0 ∧ (i = 2 ∨ i = 3)) ∨ (t = 1 ∧ i = 4))) ∨
      (k = 2 ∧ t.val = 2*c ∧ i = 6)) := by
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
      obtain ⟨_,_,_,_,_,h⟩ := es
      have sites : ∀ t : Fin 4, ∀ i : Fin 10, t.val / 2 = 0 →
          ((test.script t)[i.val]?).any (fun | .alloc _ => true | _ => false) →
          ((t = 0 ∧ (i.val = 2 ∨ i.val = 3)) ∨ (t = 1 ∧ i.val = 4)) := by cases test <;> native_decide
      have site := sites t ⟨i,small⟩ even (by simp [line])
      simp [h,grant] at mem
      rcases mem with ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ <;>
        cases List.mem_singleton.mp hit <;> exact ⟨rfl,.inl ⟨rfl,site⟩⟩
    · simp [es] at mem
  | free =>
    obtain ⟨_,h⟩ := es
    have sites : ∀ t : Fin 4, ∀ i : Fin 10,
        ((test.script t)[i.val]?).any (fun | .free _ => true | _ => false) →
        t.val = 2 * (t.val / 2) ∧ i.val = 6 := by cases test <;> native_decide
    have site := sites t ⟨i,small⟩ (by simp [line])
    simp [h,free] at mem
    obtain ⟨rfl,rfl,rfl,_⟩ := mem
    cases List.mem_singleton.mp hit
    exact ⟨rfl,.inr ⟨rfl,site⟩⟩
  | exit => simp [show watched r = [] from es] at mem

theorem request_at (hr : test.core.Runs runs) (hc : Issued runs)
    {dst} (line : (test.script t)[i]? = some (.alloc dst)) (even : t.val/2 = 0) (lt : i < third t) :
    ∃ b v u, v.fits b 8 ∧ u.fits b 8 ∧ ownAt runs t i 2 0 = some (grant 0 b v) ∧
      ownAt runs t i 3 0 = some (grant 1 b u) := by
  obtain ⟨r,at_,es⟩ := reach hr hc line lt
  rw [Events,ite_eq_left even] at es
  obtain ⟨b,v,u,hv,hu,h⟩ := es
  exact ⟨b,v,u,hv,hu,((at_position at_).mp (by simp [h])).1,((at_position at_).mp (by simp [h])).1⟩

private theorem first (hr : test.core.Runs runs) (hc : Issued runs) (small : c < 2) (hi : i = 2 ∨ i = 3) :
    ∃ b v, v.fits b 8 ∧ ownAt runs 0 i (2+c) 0 = some (grant c b v) := by
  have line : (test.script 0)[i]? = some (.alloc 1024) := by rcases hi with rfl|rfl <;> rfl
  obtain ⟨b,v,u,hv,hu,left,right⟩ := request_at hr hc line rfl (by rcases hi with rfl | rfl <;> decide)
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · exact ⟨b,v,hv,left⟩
  · exact ⟨b,u,hu,right⟩

private theorem freed (hr : test.core.Runs runs) (hc : Issued runs) (small : c < 2)
    (u : Fin 4) (eq : u.val = 2*c) :
    ∃ v, ownAt runs u 6 2 0 = some (free c (256*c) v) := by
  have line : (test.script u)[6]? = some (.free (256*c)) := by
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
    · rw [show u = 0 by omega]; rfl
    · rw [show u = 2 by omega]; rfl
  obtain ⟨r,at_,es⟩ := reach hr hc line (by unfold third; rw [eq,show 2*c % 2 = 0 by omega]; decide)
  obtain ⟨v,h⟩ := es
  rw [show u.val / 2 = c by omega] at h
  exact ⟨v,((at_position at_).mp (by simp [h])).1⟩

private theorem read_latest (ha : G.Admitted) (hs : Gen.Seq G rk) {a w : E} {u : Upd} {read v}
    (ev : G.ev a = .own t (t,i) k (.acc ⟨[.alloc c],.rmw .weak u read v⟩))
    (hw : G.Writes w) (fp : G.fp w = [.alloc c]) {state} (hv : G.wv w = .tmem state)
    (prior : rk w < rk a)
    (last : ∀ z, G.Writes z → G.In z (.alloc c) → rk z < rk a → rk z ≤ rk w) :
    v = .tmem state := by
  have hr : G.Reads a := by simp [Exec.Reads,Exec.acc?,Op.reads,ev]
  have ni := Exec.not_init_own ev
  have word : G.fp a = [.alloc c] := by simp [Exec.fp,Ev.fp,ev]
  have rf : G.rf w (.alloc c) a := (hs.rf _ _ _).2
    ⟨hr,ni,by simp [Exec.In,word],hw,by simp [Exec.In,fp],prior,last⟩
  have all : ∀ l, G.In a l → G.rf w l a := by
    intro l h; simp [Exec.In,word] at h; exact h ▸ rf
  have read := ha.rv_eq hr all (fp.trans word.symm)
    (.inl ⟨by rw [hv]; rfl,by simp [word]⟩)
  simpa [Exec.rv,Exec.acc?,ev,Op.rv?,hv] using read

/-- The full state or the one hole made by this CTA's free. -/
theorem third_value (hr : test.core.Runs runs) (hc : Issued runs) (hx : test.core.Executes runs G)
    (hs : Gen.Seq G rk) (small : c < 2) {p v}
    (third : ownAt runs 1 4 (2+c) 0 = some (grant c p v))
    {hole} (delta : Upd.eval (.dealloc (256*c) 8) (.tmem fullState) = some (.tmem hole)) :
    v = .tmem fullState ∨ v = .tmem hole := by
  obtain ⟨p₁,v₁,fit₁,first₁⟩ := first hr hc small (i := 2) (.inl rfl)
  obtain ⟨p₂,v₂,fit₂,first₂⟩ := first hr hc small (i := 3) (.inr rfl)
  let u : Fin 4 := ⟨2*c,by omega⟩
  obtain ⟨vf,release⟩ := freed hr hc small u rfl
  have ha := Gen.admitted hx hs
  obtain ⟨name,inj,cov,hn,ro,_⟩ := id hx
  have identify {t i k x} (pos : ownAt runs t i k 0 = some x) :
      ∃ e, name e = .own t i k 0 ∧ G.ev e = .own t (t,i) k x := by
    obtain ⟨e,he⟩ := cov (.own t i k 0) (by simp [Prog.evAt,pos])
    exact ⟨e,he,Prog.ev_own hn he pos⟩
  obtain ⟨a,na,ea⟩ := identify first₁
  obtain ⟨b,nb,eb⟩ := identify first₂
  obtain ⟨f,nf,ef⟩ := identify release
  obtain ⟨d,nd,ed⟩ := identify third
  obtain ⟨z,nz⟩ := cov (.init (.alloc c)) (by simp [Prog.evAt])
  have ez : G.ev z = .init (.alloc c) (.tmem TmemState.init) := by
    have h := hn z
    rw [nz] at h
    cases e : G.ev z <;> rw [e] at h <;> simp [Prog.evAt,Event.mapE] at h
    obtain ⟨rfl,rfl⟩ := h; rfl
  have only (w : E) (hw : G.Writes w) (hit : G.In w (.alloc c)) :
      w = z ∨ w = a ∨ w = b ∨ w = f ∨ w = d := by
    rcases Prog.name_cases hn (no_unit hr) w with
      ⟨l,n,e⟩ | ⟨t,i,k,j,x,n,h,e⟩
    · simp [Exec.In,Exec.fp,e] at hit
      subst l; exact .inl (inj (n.trans nz.symm))
    cases x with
    | acc access =>
      have wri : access.op.writes := by simpa [Exec.Writes,Exec.acc?,e] using hw
      have hl : Loc.alloc c ∈ access.fp := by simpa [Exec.In,Exec.fp,Ev.fp,e] using hit
      obtain ⟨rfl,hh⟩ := writes_at hr h hl wri
      rcases hh with ⟨rfl,⟨rfl,site⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,eq,rfl⟩
      · rcases site with rfl | rfl
        · exact .inr (.inl (inj (n.trans na.symm)))
        · exact .inr (.inr (.inl (inj (n.trans nb.symm))))
      · exact .inr (.inr (.inr (.inr (inj (n.trans nd.symm)))))
      · have ht : t = u := Fin.ext eq
        subst t
        exact .inr (.inr (.inr (.inl (inj (n.trans nf.symm)))))
    | _ => simp [Exec.Writes,Exec.acc?,e] at hw
  have wz : G.Writes z := (Gen.of_init ez).2.1
  have fz : G.fp z = [.alloc c] := by simp [Exec.fp,ez]
  have wa : G.Writes a := by simp [Exec.Writes,Exec.acc?,ea,grant,Op.writes]
  have fa : G.fp a = [.alloc c] := by simp [Exec.fp,ea,grant,Ev.fp]
  have wb : G.Writes b := by simp [Exec.Writes,Exec.acc?,eb,grant,Op.writes]
  have fb : G.fp b = [.alloc c] := by simp [Exec.fp,eb,grant,Ev.fp]
  have wf : G.Writes f := by simp [Exec.Writes,Exec.acc?,ef,free,Op.writes]
  have ff : G.fp f = [.alloc c] := by simp [Exec.fp,ef,free,Ev.fp]
  have fd : G.fp d = [.alloc c] := by simp [Exec.fp,ed,grant,Ev.fp]
  have za := hs.init z a (Gen.of_init ez).1
    ⟨.alloc c,by simp [Exec.In,fz],by simp [Exec.In,fa]⟩ (by rintro rfl; rw [nz] at na; cases na)
  have ab := hs.po _ _ (Prog.po_own ro ea eb (.inl (by decide)))
  have bf := through_barrier hr hc hx hs eb ef (by unfold second; split <;> decide)
  have bd := through_barrier hr hc hx hs eb ed (by decide)
  have vz : G.wv z = .tmem TmemState.init := by simp [Exec.wv,ez]
  have left := read_latest ha hs ea wz fz vz za (by
    intro w hw hl lt; rcases only w hw hl with rfl|rfl|rfl|rfl|rfl <;> omega)
  subst v₁
  let mid : TmemState := ⟨TmemState.init.sizes.set p₁ 8,8⟩
  have update : Upd.eval (.alloc p₁ 8) (.tmem TmemState.init) = some (.tmem mid) := rfl
  have va : G.wv a = .tmem mid := by rw [Exec.wv,Exec.acc?,ea]; rfl
  have right := read_latest ha hs eb wa fa va ab (by
    intro w hw hl lt; rcases only w hw hl with rfl|rfl|rfl|rfl|rfl <;> omega)
  subst v₂
  have vb : G.wv b = .tmem fullState := by
    have hh := first_two_fill fit₁ update fit₂
    rw [Exec.wv,Exec.acc?,eb]
    change (Upd.eval (.alloc p₂ 8) (.tmem mid)).getD _ = _
    rw [hh]; rfl
  have ne := hs.ne f d ⟨.alloc c,by simp [Exec.In,ff],by simp [Exec.In,fd]⟩
    (by rintro rfl; simp [nf] at nd)
  rcases lt_or_gt_of_ne ne with lt|lt
  · have hfree := read_latest ha hs ef wb fb vb bf (by
      intro w hw hl prior; rcases only w hw hl with rfl|rfl|rfl|rfl|rfl <;> omega)
    subst vf
    have val : G.wv f = .tmem hole := by
      rw [Exec.wv,Exec.acc?,ef]
      change (Upd.eval (.dealloc (256*c) 8) (.tmem fullState)).getD _ = _
      rw [delta]; rfl
    exact .inr (read_latest ha hs ed wf ff val lt (by
      intro w hw hl prior; rcases only w hw hl with rfl|rfl|rfl|rfl|rfl <;> omega))
  · exact .inl (read_latest ha hs ed wb fb vb bd (by
      intro w hw hl prior; rcases only w hw hl with rfl|rfl|rfl|rfl|rfl <;> omega))

end Lachesis.PairRoom.Sample
