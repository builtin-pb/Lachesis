import Proofs.Snapshot.Fp8Gemm.Prologue.Vote

/-! # The same entry points for arbitrary issued prefixes -/
namespace Lachesis.Gemm.Prologue
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {l : Fin 32}
  {i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {m p q r₀ w addr : Nat}
  {win : Nat → Nat → Fin 32}

/-- For the warp that enters a section its elected lane proceeds.
The number of warp meetings can depend on the warp. -/
structure Sections (v : View h runs G) (win : Nat → Nat → Fin 32) (t : Thread ℓ) : Prop where
  pc68 : Through (v.run t) 69 104 (t.2.val/32 = 0 ∧ won win t)
  pc122 : Through (v.run t) 124 143 (t.2.val/32 = 1 ∧ won win t)
  pc153 : Through (v.run t) 155 161 (t.2.val/32 = 3 ∧ won win t)
  pc172 : Through (v.run t) 174 185 (t.2.val/32 = 4 ∧ won win t)
  pc196 : Through (v.run t) 198 217 (t.2.val/32 = 5 ∧ won win t)
  pc228 : Through (v.run t) 230 240 (t.2.val/32 = 3 ∧ won win t)
  pc243 : Through (v.run t) 245 249 (t.2.val/32 = 0 ∧ won win t)

theorem cuts (v : View h runs G) (elections : Warp.Elections ℓ program runs (won win))
    (t : Thread ℓ) : Sections v win t ∧ ∃ m, Together v.run t.1 (t.2.val/32) 250 m 0 := by
  have first : Together v.run t.1 (t.2.val/32) 0 0 0 := Together.first v.start
  have a := elect9.pass (send5.pass (first.skip gap5)) elections
  have b := elect54.pass (send50.pass (a.skip gap50)) elections
  obtain ⟨⟨_,d⟩,e₀⟩ := gate57.reach (b.skip gap57) elections
  have f := elect108.pass (send104.pass (d.skip gap104)) elections
  obtain ⟨⟨_,g⟩,e₁⟩ := gate111.reach (f.skip gap111) elections
  obtain ⟨⟨_,i⟩,e₂⟩ := gate142.reach (g.skip gap142) elections
  obtain ⟨⟨_,j⟩,e₃⟩ := gate161.reach (i.skip gap161) elections
  obtain ⟨⟨_,k⟩,e₄⟩ := gate185.reach (j.skip gap185) elections
  obtain ⟨⟨_,l⟩,e₅⟩ := gate217.reach (k.skip gap217) elections
  obtain ⟨_,endAt⟩ := (l.skip directly) t rfl rfl
  exact ⟨⟨e₀ t rfl rfl,e₁ t rfl rfl,e₂ t rfl rfl,e₃ t rfl rfl,e₄ t rfl rfl,
    e₅ t rfl rfl,peer elections endAt⟩,_,l.skip gap248⟩

theorem publish (b : Frontier (v.run t) i 250 m 0) :
    Frontier (v.run t) (i+1) 251 m 0 ∧
      (i < (runs t).length → ownAt runs t i 0 0 = some (.fence (.restricted .mbarInit))) := by
  suffices go : i < (runs t).length →
      (v.run t).st (i+1) = ((v.run t).st i).adv ∧
      ownAt runs t i 0 0 = some (.fence (.restricted .mbarInit)) by
    refine ⟨b.next (by decide) le_rfl ?_,fun h => (go h).2⟩
    intro live
    obtain ⟨pc,c⟩ := b.active live
    rw [(go live).1]
    exact ⟨congrArg Nat.succ pc,c.clean,c.word,c.round,c.eligible⟩
  intro live
  obtain ⟨pc,c⟩ := b.active live
  have line := fence
  rw [← pc] at line
  have ready : Ready ((ℓ.prog program).env t) ((v.run t).st i) :=
    Can.valid line rfl c.clean ⟨(),_,_,rfl⟩
  have hit := List.getElem?_eq_getElem live
  obtain ⟨⟨⟩,h⟩ := took line rfl c.clean (ready.valid ((v.run t).step hit))
  simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  exact ⟨h.2.symm,by rw [ownAt,hit,← h.1]; rfl⟩

structure Round (v : View h runs G) (t : Thread ℓ) (i j m : Nat) : Prop where
  published : Frontier (v.run t) i 250 m 0
  release : i < (runs t).length → ownAt runs t i 0 0 = some (.fence (.restricted .mbarInit))
  arrive : Frontier (v.run t) (i+1) 251 m 0
  count : i+1 < (runs t).length → ∃ z,
    ownAt runs t (i+1) 2 0 = some (Project.Cluster.access ((ℓ.prog program).env t) 0 (some .relaxed) z)
  next : Frontier (v.run t) (i+2) 252 (m+1) 1
  acquire : Frontier (v.run t) j 371 (m+1) 1
  doneAt : j < (runs t).length → ∃ z,
    ownAt runs t j 2 0 = some (Project.Cluster.access ((ℓ.prog program).env t) 1 none z)
  after : Frontier (v.run t) (j+1) 372 (m+2) 2
  allArrive : Together v.run t.1 (t.2.val/32) 252 (m+1) 1
  allLeave : Together v.run t.1 (t.2.val/32) 372 (m+2) 2

theorem round (v : View h runs G) (elections : Warp.Elections ℓ program runs (won win))
    (t : Thread ℓ) : ∃ i j m, Round v t i j m := by
  obtain ⟨m,b⟩ := (cuts v elections t).2
  have step : Together v.run t.1 (t.2.val/32) 251 m 0 := by
    intro u hu hw
    obtain ⟨i,p⟩ := b u hu hw
    exact ⟨i+1,(publish p).1⟩
  have arrivals : Together v.run t.1 (t.2.val/32) 252 (m+1) 1 := by
    intro u hu hw
    obtain ⟨i,p⟩ := step u hu hw
    exact ⟨i+1,(step.cluster (ord := some .relaxed) v.met rfl arrive hu hw p).1⟩
  have waiting := arrivals.skip gap348
  obtain ⟨i,base⟩ := b t rfl rfl
  obtain ⟨p,pub⟩ := publish base
  obtain ⟨z,ev⟩ := step.cluster (ord := some .relaxed) v.met rfl arrive rfl rfl p
  obtain ⟨j,_,w⟩ := z.gapTo gap348
  obtain ⟨a,q⟩ := waiting.cluster (ord := none) v.met rfl wait rfl rfl w
  refine ⟨i,j,m,base,pub,p,ev,z,w,q,a,arrivals,?_⟩
  intro u hu hw
  obtain ⟨k,hk⟩ := waiting u hu hw
  exact ⟨k+1,(waiting.cluster (ord := none) v.met rfl wait hu hw hk).1⟩

end Lachesis.Gemm.Prologue
