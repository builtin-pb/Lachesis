import Proofs.Snapshot.Fp4Gemm.EndsLife
import Proofs.Snapshot.Fp4Gemm.ValidAlloc

/-! # Nothing leaks

Only an allocator's word ever holds columns (`elsewhere`), and in a complete execution each allocator's last step frees them all. -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins}

/-- A value that is neither an allocator's state nor an open round of a warpgroup. -/
def Plain : Val → Prop | .tmem _ => False | .wg _ a => a = 0 | _ => True

theorem Plain.eval {up : Upd} {x : Val} (h : Plain x) (no : ∀ a b c, up ≠ .wg a b c) : Plain ((up.eval x).getD x) := by
  cases h' : up.eval x with
  | none => exact h
  | some y =>
    change Plain y
    cases up <;> cases x <;> simp only [Upd.eval,Upd.mbStep,reduceCtorEq] at h' <;> first
      | (exact h.elim; done)
      | (exact absurd rfl (no _ _ _); done)
      | (split at h' <;> (try split at h') <;> cases h' <;> trivial)
      | (cases h'; trivial)
      | (obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h'; trivial)

/-- **What a location other than an allocator's word holds is plain.** -/
theorem elsewhere (W : Whole T) (e : E) : (G.Reads e → (∀ u, ¬G.In e (.alloc u)) → Plain (G.rv e)) ∧ (G.Writes e → (∀ u, ¬G.In e (.alloc u)) → Plain (G.wv e)) := by
  refine v.admitted.along v.index.part.events.finite_noninitial (Q := fun e => (G.Reads e → (∀ u, ¬G.In e (.alloc u)) → Plain (G.rv e)) ∧
    (G.Writes e → (∀ u, ¬G.In e (.alloc u)) → Plain (G.wv e))) (fun e ih => ?_) e
  have read (rd : G.Reads e) (away : ∀ u, ¬G.In e (.alloc u)) : Plain (G.rv e) := by
    rcases v.admitted.wf.rv_wf e rd with ⟨_,w,l,rf,eq⟩ | ⟨⟨n,eq,_⟩,_⟩
    · obtain ⟨ww,_,aw,ae⟩ := v.admitted.wf.rf_wf _ _ _ rf
      rw [eq]
      refine (ih w (.inr ⟨l,rf⟩)).2 ww fun u at_ => ?_
      have only : G.fp w = [.alloc u] := by
        by_cases init : G.IsInit w
        · exact (Valid.init_value v init at_).1
        · obtain ⟨_,act⟩ := Exec.access_of (.inr ww) init; exact (Valid.stepped W.total T act at_).1
      rw [Exec.In,only,List.mem_singleton] at aw
      exact away u (aw ▸ ae)
    · rw [eq]; trivial
  refine ⟨read,fun wr away => ?_⟩
  by_cases init : G.IsInit e
  · obtain ⟨l,x,ev⟩ := id init
    have owed := KLaunch.init_owed ℓ program l
    rw [(Valid.init_value v init (l := l) (by simp [Exec.In,Exec.fp,ev])).2]
    change Plain (ℓ.init program l)
    cases l with
    | alloc u => exact (away u (by simp [Exec.In,Exec.fp,ev])).elim
    | wg u k => rfl
    | byte n p o =>
      unfold KLaunch.init Loc.init
      cases p with
      | none => dsimp only; split <;> [trivial; (split <;> trivial)]
      | some _ => trivial
    | heap k b =>
      change Plain (match (ℓ.allocs[k]?).bind (·.init b) with | some n => Val.num n.val | none => .leftover)
      split <;> trivial
    | _ => trivial
  obtain ⟨x,act⟩ := Exec.access_of (.inr wr) init
  -- An update leaves a plain value where it read one.
  have step {p : Perf} {s : Strength (Rd × Wr)} {up : Upd} {b : Option (Use p)} {y : Val} (act : G.acc? e = some ⟨p,.rmw s up b y⟩) (no : ∀ a b c, up ≠ .wg a b c) :
      Plain (G.wv e) := by
    have rv : G.rv e = y := by simp [Exec.rv,act,Op.rv?]
    have wv : G.wv e = (up.eval y).getD y := by
      unfold Exec.wv
      cases ev : G.ev e with
      | init => exact (init ⟨_,_,ev⟩).elim
      | _ => rw [act]
    rw [wv]
    exact Plain.eval (rv ▸ read (by rw [Exec.Reads,act]; rfl) away) no
  cases Valid.seen T W.total act with
  | @own t p m k j r a D name ev A =>
    obtain ⟨fp,op⟩ := a
    have acc : G.acc? e = some ⟨.thread,op.mapR Empty.elim⟩ := by rw [Exec.acc?,ev]
    have wr' : op.writes = true := by rw [Exec.Writes,Exec.acc?,ev] at wr; rwa [← Warp.writes_mapR Empty.elim]
    cases op with
    | write => simp [Exec.wv,Exec.acc?,ev,Op.mapR,Plain]
    | fresh => simp [Exec.wv,Exec.acc?,ev,Op.mapR,Plain]
    | rmw s up b y =>
      refine step acc fun a b c => ?_
      rintro rfl
      cases A with
      | moved h => cases h.1
      | query _ o _ | peek _ o => rcases o with o | o <;> cases o
      | count _ _ o => rcases o with ⟨_,_,o⟩ | ⟨_,_,_,o⟩ <;> cases o
      | bar _ o => rcases o with ⟨_,_,_,_,o⟩ | ⟨_,_,_,o⟩ <;> cases o
      | _ => rename_i o; cases o
    | _ => cases wr'
  | @unit p g a ev A =>
    obtain ⟨fp,op⟩ := a
    have acc : G.acc? e = some ⟨.unit,op⟩ := by rw [Exec.acc?,ev]
    have wr' : op.writes = true := by rw [Exec.Writes,Exec.acc?,ev] at wr; exact wr
    cases op with
    | write => simp [Exec.wv,Exec.acc?,ev,Plain]
    | copy s =>
      have : G.wv e = G.rv s := by simp [Exec.wv,Exec.acc?,ev]
      rw [this]
      obtain ⟨fp',y,hs⟩ := Valid.copy_source T W.total ev
      refine (ih s (.inl ⟨⟨_,by rw [Exec.issueOf,hs],by rw [Exec.issueOf,ev]⟩,by simp [Exec.Writes,Exec.acc?,hs,Op.writes],by simp [Exec.Writes,Exec.acc?,ev,Op.writes]⟩)).1 (by rw [Exec.Reads,Exec.acc?,hs]; rfl) fun u at_ => ?_
      rcases (Valid.stepped W.total T (show G.acc? s = some _ by rw [Exec.acc?,hs]) at_).2 with ⟨_,st⟩ | ⟨_,_,_,_,no | no⟩
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,no⟩ := st.made; cases hs.symm.trans no
      · cases hs.symm.trans no
      · cases hs.symm.trans no
    | rmw s up b y =>
      refine step acc fun a b c => ?_
      rintro rfl
      cases A with | moved h => cases h.1 | pay _ _ o => cases o
    | _ => cases wr'

/-- **No Tensor Memory is held at the end.** -/
theorem no_leak (D : Done T) : ¬G.Leak := by
  rintro ⟨w,owed,last⟩
  have wr := Exec.writes_of_owed owed
  obtain ⟨u,at_⟩ : ∃ u, G.In w (.alloc u) := by
    by_contra! away
    have := (elsewhere D.toWhole w).2 wr away
    revert this owed
    cases G.wv w <;> simp [Plain,Val.owed]
  by_cases init : G.IsInit w
  · rw [(Valid.init_value v init at_).2] at owed
    exact Bool.false_ne_true ((KLaunch.init_owed ℓ program (.alloc u)).symm.trans owed)
  obtain ⟨x,act⟩ := Exec.access_of (.inr wr) init
  rcases (Valid.stepped D.total T act at_).2 with ⟨n,st⟩ | ⟨_,_,_,_,no | no⟩
  swap; · simp [Exec.Writes,Exec.acc?,no,Op.writes,Op.mapR] at wr
  swap; · simp [Exec.Writes,Exec.acc?,no,Op.writes,Op.mapR] at wr
  have value := (st.states D.total).2
  by_cases final : n = 2
  · subst final; rw [value,Valid.released.1] at owed; cases owed
  -- The CTA's own lane 0 frees it later.
  obtain ⟨t₀,_,_,_,_,_,_,_,pa,_⟩ := id st.made
  have cta : u < 2 * crowd ℓ := by have := T.host.pair_lt t₀; omega
  obtain ⟨t,home,zero⟩ := lane T.host cta (l := 0) (by decide)
  obtain ⟨m,r,a⟩ := D.did (Valid.allot_made zero _ _ (.tail _ (.tail _ (.head _))))
  obtain ⟨y,rec⟩ : ∃ y, (r.own[2]?).bind (·[0]?) = some (.acc ⟨[.alloc t.1],.rmw .weak (.dealloc 0 16) none y⟩) := by
    obtain ⟨_,y,_,_,_,shape,_⟩ := Shape.dealloc a.clean (la := .alloc t.1) rfl Valid.paired_env (Valid.peer_eq T.host).1 (k := 16) rfl
      (locate_span ℓ program t.1 t.2 (by decide) (by decide)) a.took
    exact ⟨y,by rw [shape,Valid.leads T.host]; simp [syncEvs,zero]⟩
  obtain ⟨f,name,ev⟩ := a.own D.toWhole rec
  have three : Valid.Step T u 2 f := ⟨⟨t,m,r,2,_,y,a,zero,by unfold pair; omega,by simp only [OfNat.ofNat_ne_zero,ite_false]; unfold rank; omega,by simp,name,
    by rw [ev,home]; rfl⟩,by decide⟩
  obtain ⟨_,wf,_,_,af⟩ := three.facts
  exact last f (v.admitted.co_of_cause wr wf ⟨_,at_,af⟩ (by rintro rfl; exact final (st.index three)) (st.before D.total three (by have := st.small; omega)))

end Lachesis.Fp4
