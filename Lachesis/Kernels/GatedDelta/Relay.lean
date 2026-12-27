import Kernels.GatedDelta.Links

/-! # Order within a thread, and through a third thread

Two uses by one thread are in its own order if both are ordinary
accesses, or if tensor core operations are pipelined. A buffer that one
thread fills again and again by copies is refilled behind the wait for
the thread that read it: `Uses.relay`. -/

namespace Lachesis.GatedDelta
open Front Exec Protocol
open Scene (slow)

/-- The second use follows the first in one thread. -/
def Link.self (u u' : Use) : Bool := match u.how, u'.how with
  | none, none => !u.zone.tensor
  | some a, some b => u.zone.tensor && pipes (a,u.operand) (b,u'.operand) && !decide (a = .tcCp true)
  | _, _ => false

namespace Scene
variable {k : KLaunch} {d : KDecoded} {H : History k d} {t t' v : Thread k} {σ : Scene H} {e e' : H.E} {l : Loc} {i i' n n' : Nat} {c c' : Cue} {u u' : Use}

/-- **One thread's two uses.** -/
theorem Uses.self (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t i' n' c' u') (f : fit u = true) (f' : fit u' = true) (tens : u.zone.tensor = u'.zone.tensor)
    (lt : Before (i,n,c) (i',n',c')) (ok : Link.self u u' = true) : H.X.Cause e e' := by
  have kd := U.kind f
  unfold fit at f f'
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at f f'
  have op1 := U.spot
  have op2 := U'.spot
  obtain ⟨r,b,x,τ,A,T,N⟩ := op1
  obtain ⟨r',b',x',τ',A',T',N'⟩ := op2
  have P : Plain H e t b x.recd τ := ⟨T,by rw [N.1,f.1.1.1]; rfl,by rw [N.2.2.1]; intro a h; rw [h] at f; exact absurd f.1.2 (by simp),by rw [N.2.1]; exact f.1.1.2⟩
  have P' : Plain H e' t b' x'.recd τ' := ⟨T',by rw [N'.1,f'.1.1.1]; rfl,by rw [N'.2.2.1]; intro a h; rw [h] at f'; exact absurd f'.1.2 (by simp),by rw [N'.2.1]; exact f'.1.1.2⟩
  have less : b < b' := A.lt A' (index_lt A.cue A'.cue lt)
  have h1 := N.2.1; have h2 := N'.2.1
  unfold Link.self at ok
  split at ok
  · next e1 e2 =>
    rw [e1] at h1; rw [e2] at h2
    obtain ⟨p,a,ha⟩ := T.own h1
    obtain ⟨p',a',ha'⟩ := T'.own h2
    have po := H.po ha ha' (.inl less)
    have ne : e ≠ e' := by rintro rfl; rw [ha] at ha'; simp only [Event.own.injEq,Prod.mk.injEq,true_and] at ha'; omega
    exact (BaseCause.of_po_acc po ha ha').cause ne (P.fast (by rw [h1]; rfl)) (P'.fast (by rw [h2]; rfl))
  · next op op' e1 e2 =>
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at ok
    obtain ⟨⟨z,pp⟩,nc⟩ := ok
    rw [e1] at h1; rw [e2] at h2
    obtain ⟨s,y,he,hs⟩ := T.unit h1 (fun h => f.1.1.2 (h ▸ e1))
    obtain ⟨s',y',he',hs'⟩ := T'.unit h2 (fun h => f'.1.1.2 (h ▸ e2))
    have pipe : H.X.Pipe e e' := ⟨s,s',op,op',⟨by simp [issueOf,he],by simp [asyncOp,hs]⟩,⟨by simp [issueOf,he'],by simp [asyncOp,hs']⟩,H.po hs hs' (.inl less),
      by rw [T.operand,T'.operand,N.2.2.1,N'.2.2.1]; exact pp,fun h => (nc h).elim⟩
    have ne : e ≠ e' := by
      rintro rfl
      rw [he] at he'
      cases he'
      rw [hs] at hs'; simp only [Event.own.injEq,Prod.mk.injEq,true_and] at hs'; omega
    have space : H.X.space l = .tmem := by
      rcases kd with ⟨h,-⟩ | ⟨-,h⟩
      · exact h
      · rw [z] at h; cases h
    have nt {op : AsyncOp} {e : H.E} {s : H.E} {y} (he : H.X.ev e = .unit s y) : H.X.proxy e ≠ .texture := by
      simp only [Exec.proxy,he]
      split_ifs <;> decide
    exact pipe.toBase.on_cell U.at_ U'.at_ space ne (by rw [T.operand]; exact P.operand) (by rw [T'.operand]; exact P'.operand) (nt (op := op) he) (nt (op := op') he')
  · cases ok

/-- How a thread that has waited at `q₀` passes it on by its arrival at `q₁`: the arrival is its own, or a commit's behind a
release fence for shared memory. -/
inductive Passes (S : List Line) (q₀ q₁ : Nat) (via : Option AsyncOp) : Prop
  | own (no : via = none) : Passes S q₀ q₁ via
  | commit {q : Nat} {s : Line} (by_ : via = some .commit) (h₀ : q₀ < q) (h₁ : q < q₁) (hs : S[q]? = some s) (fence : s.2.2.sync = .fence (.restricted (.sharedCta false))) :
      Passes S q₀ q₁ via

/-- **Through a third thread.** The thread `t` is over with the use at its arrival `r₁`. The thread `v` waits for it at `q₀` and
arrives at `q₁`. The thread `t'` waits for that at `r₀` and then uses the bytes again, by the same proxy. -/
theorem Uses.relay {r₁ r₀ q₀ q₁ : Nat} {s₁ s₀ z₀ z₁ : Line} {w w' : MbWord} {m m' p μ μ' p' : Nat} {y y' : Channel} {bk bk' : Bool} {j j' o o' : Nat} {st st' : Seat} {via via' : Option AsyncOp}
    (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t' i' n' c' u') (hc : t.1 = v.1) (hc' : v.1 = t'.1) (f : fit u = true) (f' : fit u' = true) (ne : e ≠ e')
    (one : slow u.how = slow u'.how) (sh : u.zone.tensor = false) (sh' : u'.zone.tensor = false) (gen : ∀ op, u'.how = some op → op.tcgen05 = false)
    (hs₁ : (σ.lines t)[r₁]? = some s₁) (sync₁ : s₁.2.2.sync = .tell y bk j o st via) (tick₁ : s₁.tick t = some (.arrive w m p))
    (out : ∀ {r}, (σ.lines t)[r]? = some (i,n,c) → Exits (σ.lines t) r r₁ u.how via)
    (hz₀ : (σ.lines v)[q₀]? = some z₀) (wait₀ : z₀.tick v = some (.wait w m')) (lt : m < m')
    (hz₁ : (σ.lines v)[q₁]? = some z₁) (sync₂ : z₁.2.2.sync = .tell y' bk' j' o' st' via') (tick₂ : z₁.tick v = some (.arrive w' μ p')) (less : q₀ < q₁)
    (pass : Passes (σ.lines v) q₀ q₁ via')
    (hs₀ : (σ.lines t')[r₀]? = some s₀) (wait₁ : s₀.tick t' = some (.wait w' μ')) (lt' : μ < μ') (before : ∀ {r}, (σ.lines t')[r]? = some (i',n',c') → r₀ < r) : H.X.Cause e e' := by
  have kd := U.kind f
  have kd' := U'.kind f'
  unfold fit at f f'
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at f f'
  obtain ⟨r,b,x,τ,A,P,hh⟩ := U.usual f.1.1.1 f.1.1.2 (by intro a h; rw [h] at f; exact absurd f.1.2 (by simp))
  obtain ⟨r',b',x',τ',A',P',hh'⟩ := U'.usual f'.1.1.1 f'.1.1.2 (by intro a h; rw [h] at f'; exact absurd f'.1.2 (by simp))
  have own : Local H t e := by
    rcases kd with ⟨-,h⟩ | ⟨h,-⟩
    · rw [sh] at h; cases h
    · exact h
  have own' : Local H t' e' := by
    rcases kd' with ⟨-,h⟩ | ⟨h,-⟩
    · rw [sh'] at h; cases h
    · exact h
  have cta (t : Thread k) : H.X.cta t = (t.1 : Nat) := by
    obtain ⟨_,_,_,_,_,hcta,_⟩ := H.graph
    rw [hcta]; rfl
  have turn {w : MbWord} {m : Nat} : ∀ {a b : Fin k.nctas}, a = b → ∀ {q}, (σ.J b).happened (.wait w m) q → (σ.J a).happened (.wait w m) q := by rintro _ _ rfl q h; exact h
  -- the head of the second access, and its wait
  obtain ⟨z,head,tc⟩ : ∃ z, Head H e' t' b' z ∧ H.X.tcgen05 z = false := by
    cases ho : τ'.how with
    | none =>
      obtain ⟨_,⟨fp,op⟩,he⟩ := P'.touch.own ho
      obtain ⟨op',hop,hp⟩ := P'.touch.usual P'.usual
      simp only [Exec.acc?,he,Option.mem_def,Option.some.injEq] at hop
      subst hop
      refine ⟨e',⟨⟨_,_,he⟩,.inl rfl⟩,?_⟩
      simp only [Exec.tcgen05,he]
      cases op <;> first | rfl | cases hp
    | some op =>
      obtain ⟨b,a,he,hb⟩ := P'.touch.unit ho (fun h => P'.issue (h ▸ ho))
      exact ⟨b,⟨⟨_,_,hb⟩,.inr ⟨P'.obj,by simp [issueOf,he]⟩⟩,by simpa [Exec.tcgen05,hb] using gen op (hh' ▸ ho)⟩
  obtain ⟨q,_,hq,path,markq,-,hnq⟩ := A'.behind (r₁ := 0) hs₀ wait₁ (before A'.cue) head (fun h => by rw [tc] at h; cases h)
  -- the arrival of the third thread
  obtain ⟨a₂,n₂,x₂,A₂,hn₂,mark₂,path₂⟩ := σ.heard hc' hz₁ tick₂ (turn hc' hq) lt' (seat hz₁ tick₂)
  have mid : ∃ q', (σ.J v.1).happened (.wait w m') q' ∧ H.X.Along e q' q := by
    rcases A₂.tells sync₂ mark₂ hn₂ with ⟨-,_,ha,_,_,rfl⟩ | ⟨op,s,_,_,hv,ha,hs,-⟩
    · obtain ⟨q',_,hq',path',-⟩ := A₂.behind (r₁ := 0) hz₀ wait₀ less (z := a₂) ⟨⟨_,_,ha⟩,.inl rfl⟩ (fun h => by rw [plain_arrive ha] at h; cases h)
      exact ⟨q',hq',Exec.BasePath.along (path'.trans path₂) e⟩
    · cases pass with
      | own no => rw [no] at hv; cases hv
      | @commit g sg by_ h₀ h₁ hg fence =>
        rw [by_] at hv; cases hv
        have len : n₂ ≤ (σ.tags v).length := (List.getElem?_eq_some_iff.mp A₂.tag).1.le
        obtain ⟨ng,xg,lg,Ag⟩ := σ.reached hg (fun l => by rw [Line.Loose,fence] at l; cases l.1) len (A₂.spot ▸ h₁)
        have fg := Ag.fits.sync.2
        rw [fence] at fg
        obtain ⟨φ,_,hφ⟩ := Ag.makes fg
        have cφ : H.X.tcgen05 φ = false := by simp [Exec.tcgen05,hφ]
        obtain ⟨q',_,hq',path',-⟩ := Ag.behind (r₁ := 0) hz₀ wait₀ h₀ (z := φ) ⟨⟨_,_,hφ⟩,.inl rfl⟩ (fun h => by rw [cφ] at h; cases h)
        obtain ⟨-,obs,-⟩ := (σ.sound v.1).acquired (turn hc' hq) ⟨_,_,mark₂,hn₂⟩ lt'
        obtain ⟨_,eq⟩ := markq.record.wait hnq
        have acq : H.X.AcqPattern q q := ⟨⟨_,by simp only [Exec.acc?,eq]; exact rfl,rfl,fun _ => rfl⟩,by simp [Exec.acq,Exec.acc?,eq,Op.acq],.inl rfl⟩
        refine ⟨q',hq',(Exec.BasePath.along path' e).trans (.single (.inr (.inl ⟨?_,?_,?_⟩)))⟩
        · have strong : H.X.strong a₂ := by simp [Exec.strong,Exec.scope?,Exec.acc?,ha,Access.signal,Op.scope?]
          refine ⟨.inr ⟨a₂,q,⟨by simp [Exec.rel,hφ],.inr ⟨strong,.inr ⟨by simp [Exec.Writes,Exec.acc?,hφ],_,by simp [issueOf,ha],by simp [asyncOp,hs],H.po hφ hs (.inl lg)⟩⟩⟩,obs,acq⟩,?_,by rintro rfl; rw [hφ] at eq; cases eq⟩
          have cv : H.X.ctaOf φ = v.1 := by simp only [Exec.ctaOf,Exec.thOf,hφ]; exact cta _
          have cq : H.X.ctaOf q = t'.1 := by simp only [Exec.ctaOf,Exec.thOf,eq]; exact cta _
          have cc : H.X.ctaOf φ = H.X.ctaOf q := cv.trans ((congrArg Fin.val hc').trans cq.symm)
          refine ⟨.inr ⟨?_,?_⟩,by simp [Exec.proxy,hφ,eq],fun h => ?_⟩
          · simp only [Exec.ScopeIncludes,Exec.scope?,hφ,Exec.cluOf,cc]
          · simp only [Exec.ScopeIncludes,Exec.scope?,Exec.acc?,eq,Option.bind_some,Op.scope?,Op.mapR,cc]
          · exfalso; rcases h with h | h <;> simp [Exec.Reads,Exec.Writes,Exec.acc?,hφ] at h
        · unfold Exec.Restricts
          rw [hφ]
          have cv : H.X.ctaOf φ = v.1 := by simp only [Exec.ctaOf,Exec.thOf,hφ]; exact cta _
          refine ⟨?_,fun l hl => ⟨(own l hl).1,(own l hl).2.trans ((congrArg Fin.val hc).trans cv.symm)⟩⟩
          obtain ⟨⟨_,op⟩,hop,hp⟩ := P.touch.usual P.usual
          rw [Option.mem_def] at hop
          have wr (h : op.writes = true) : H.X.Writes e := by
            unfold Exec.Writes
            split
            · trivial
            · rw [hop]; exact h
          cases op with
          | rmw s => cases hp
          | fresh => cases hp
          | nc => cases hp
          | read => exact .inl (by rw [Exec.Reads,hop]; rfl)
          | _ => exact .inr (wr rfl)
        · exact restricts_all (by simp [Exec.IsRestrictedFence,eq]) e
  obtain ⟨q',hq',way⟩ := mid
  obtain ⟨a,n₁,x₁,A₁,hn₁,mark₁,path₁⟩ := σ.heard hc hs₁ tick₁ (turn hc hq') lt (seat hs₁ tick₁)
  have all : H.X.BaseCause e e' := (((A.leaves P.touch P.obj A₁ sync₁ mark₁ hn₁ (hh ▸ out A.cue)).1.path path₁).trans way).path path
  cases hs : slow τ.how with
  | false => exact all.cause ne (P.fast hs) (P'.fast (by rw [hh',← one,← hh]; exact hs))
  | true =>
    obtain ⟨p1,c1⟩ := P.slow hs own U.at_
    obtain ⟨p2,c2⟩ := P'.slow (by rw [hh',← one,← hh]; exact hs) own' U'.at_
    exact .inl (all.one_proxy ne (p1.trans p2.symm) (.inr (c1.trans ((congrArg Fin.val (hc.trans hc')).trans c2.symm))))

end Scene
end Lachesis.GatedDelta
