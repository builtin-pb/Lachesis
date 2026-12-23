import Proofs.Snapshot.Fp4Gemm.HandleBase
import Proofs.Snapshot.Fp4Gemm.Ready.Kinds
import Proofs.Kit.Matrix.Handoff

/-! # The loads of Tensor Memory's address return 0

Lane 0 of a CTA's warp 0 allocates all of Tensor Memory, whose base is then 0, stores the address and comes to barrier 2. A
thread loads the address after it has waited there. So its load follows the store, and nothing else ever writes the word. -/
namespace Lachesis.Fp4
open Front Static Project Warp Named
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} {t s : Thread ℓ} {k m g : Nat} {c : Slot} {r : StepOut Loc} {e : E}

/-- A call of a slot whose step the machine has: its record is of it. -/
theorem Told.ready (T : Told v wins t m) (n : Reckoned) (h : Host ℓ) (hc : (tape t (wins t))[m]? = some c) (some' : c.op.isSome)
    (row : (runs t)[m]? = some r) (can : Flow.Can ((ℓ.prog program).env t) ((v.run t).st m) (callAt t c.spot (data ((v.run t).st m)))) :
    Took ((ℓ.prog program).env t) ((v.run t).st m) (callAt t c.spot (data ((v.run t).st m))) r ((v.run t).st (m+1)) := by
  have at' := at_slot h v t (wins t) hc T
  have call := call_line n h (List.mem_of_getElem? hc) some' ((v.run t).st m)
  refine slot_took n h hc some' at' (Ready.valid ?_ ((v.run t).step row))
  obtain ⟨_,_,body⟩ := at'
  obtain ⟨j,op⟩ := Option.isSome_iff_exists.mp some'
  simp only [op] at body
  obtain ⟨_,i,_,hi,stepsOf⟩ := body
  have : c.call ((v.run t).st m) = some i := by simp [Slot.call,op,hi]
  obtain rfl := Option.some.inj (this.symm.trans call)
  obtain ⟨ch,r',z,step⟩ := can
  exact ⟨r',z,(stepsOf r' z).mpr ⟨ch,step⟩⟩

section
variable (R : Reach v live) (K : Kept v) (n : Reckoned) (h : Host ℓ) (won : Elections ℓ program runs wins) (steps : Steps ℓ) (fetch : Fetches v)
include R n h won steps fetch

/-- No loader of a CTA whose thread passed the head comes to barrier 2, whatever it reads. -/
theorem loaders_out (hm : m < live t) (T : Told v wins t (m+1)) (hc : (tape t (wins t))[m]? = some c) (spot : c.spot = ⟨0,0,0,0,156⟩)
    (s : Thread ℓ) (k : Nat) (cta : s.1.val = t.1.val) (five : kind s = 5) (hk : k < (runs s).length) :
    ((v.run s).st k).pc ≠ 378 ∧ ((v.run s).st k).pc ≠ 644 := by
  obtain ⟨g,a,hg,at_,_⟩ := gate_at h s (wins s)
  have low : gate s = ⟨0,0,0,0,125⟩ := by
    unfold gate Role.gate; rw [ite_eq_left (show (role s true).w = 5 from five)]
  have le := all_came R n h won steps fetch hm hc spot (fun m' le => T m' (by omega)) (show pair s = pair t by unfold pair; rw [cta]) hg (at_.trans low)
  rcases Nat.lt_or_ge k g with lt | ge
  · have T' : Told v wins s k := told_early R n h won steps fetch hg at_ (by omega) (.inl five)
    obtain ⟨b,hb⟩ : ∃ b, (tape s (wins s))[k]? = some b := ⟨_,List.getElem?_eq_getElem (lt.trans (List.getElem?_eq_some_iff.mp hg).1)⟩
    have pc : ((v.run s).st k).pc = b.spot.pc := (at_slot h v s (wins s) hb T').1
    have up := (sorted_index (tape_sorted s (wins s)) hb hg).1.mpr lt
    rw [at_,low,Spot.lt_def] at up
    dsimp only at up
    rw [pc]; omega
  · obtain ⟨q,i,site,calm'⟩ := h.beyond (v.run s) (v.start s) hg at_ (told_early R n h won steps fetch hg at_ le (.inl five)) ge hk
    rw [ite_eq_left five] at calm'
    constructor <;> intro pc <;> rw [pc] at site
    · cases site.symm.trans site378; cases calm'
    · cases site.symm.trans site644; cases calm'

include K in
/-- **A thread past its gate follows the store of the address.** -/
theorem stored (hm : m < live t) (T : Told v wins t m) (hc : (tape t (wins t))[m]? = some c) (spot : c.spot = loads t) (ne : kind t ≠ 5) :
    ∃ (e₀ : E) (t₀ : Thread ℓ) (k₀ q₀ : Nat), G.ev e₀ = .own t₀ (t₀,k₀) q₀ (.acc ⟨bytes t.1 hand 4,.write .weak 0⟩) ∧
      (∀ e j, j < 4 → G.Writes e → ¬G.IsInit e → G.In e (word' t.1.val j) → e = e₀) ∧
      ∀ {q st x}, G.ev q = .own t (t,m) st (.acc x) → G.tcgen05 q = false → G.BasePath e₀ q := by
  have early : ∀ {s : Thread ℓ} {p : Nat}, p < 379 → (⟨0,0,0,0,p⟩ : Spot) < loads s := fun {s p} lt => by
    unfold loads; rw [Spot.lt_def]
    refine .inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩⟩⟩
    dsimp only; split <;> omega
  have sorted {s : Thread ℓ} := tape_sorted s (wins s)
  -- The thread's own wait at the barrier.
  obtain ⟨g,cg,hg,atg,opg,_⟩ := gate_at h t (wins t)
  have gm : g < m := (sorted_index sorted hg hc).1.mp (by rw [atg,spot]; exact gate_early t ne)
  obtain ⟨rg,rowg,validg,okg,-⟩ := T g gm cg hg
  have rung := slot_took n h hg opg (at_slot h v t (wins t) hg fun m' lt => T m' (lt.trans gm)) validg
  have isBar : callAt t cg.spot (data ((v.run t).st g)) = .bar (.imm 2) (.imm 160) .sync := by
    rw [atg]
    unfold gate Role.gate
    rw [ite_eq_right (show (role t true).w ≠ 5 from ne)]
    split <;> rfl
  rw [isBar] at rung
  obtain ⟨mt,x,y,eqg,_⟩ := Shape.barrier okg (id := 2) (c := 160) rfl rfl rung
  -- The barrier's crew.
  obtain ⟨m₁,c₁,h₁,_,_,at₁⟩ := (half_at (t := t) (win := wins t) (i := 5) (p := ⟨0,0,0,0,156⟩)).mp rfl
  have lt₁ : m₁ < m := (sorted_index sorted h₁ hc).1.mp (by rw [at₁,spot]; exact early (by decide))
  have C : Crew runs t.1.val 2 (sitting ℓ false t.1.val) 160 := crew h v t.1.isLt fun s k cta five hk =>
    loaders_out R n h won steps fetch (lt₁.trans hm) (fun m' lt => T m' (by omega)) h₁ at₁ s k cta five hk
  have wait : Waits runs t.1.val 2 t g := ⟨rg,rowg,by
    rw [eqg]
    exact .own (a := ⟨_,.read (.strong .acquire .cta) (.wait (.past x.phase)) y⟩) (List.mem_append_right _ (.tail _ (.head _))) (.head _) (.head _) rfl⟩
  have occ : ownAt runs t g 3 0 = some (.acc ⟨[.bar t.1.val 2],.read (.strong .acquire .cta) (.wait (.past x.phase)) y⟩) := by
    rw [ownAt,rowg,eqg]; rfl
  obtain ⟨w,posw⟩ := R.whole t g (gm.trans hm) 3 0 _ occ
  have evw := v.index.own posw rowg (by simpa [ownAt,rowg] using occ)
  -- The allocating lane's arrival there.
  let t₀ : Thread ℓ := (t.1,⟨0,by rw [h.threads]; decide⟩)
  have first : kind t₀ = 0 := by simp [t₀,kind]
  obtain ⟨a,i,hit,_,posa,path⟩ := passes v.index C v.admitted (fun s hs => (mem_sitting.mp hs).1) (t := t₀) (t' := t) (j := g)
    (mem_sitting.mpr ⟨rfl,show kind t₀ ≠ 5 by omega⟩) wait rfl posw
  obtain ⟨u,eva⟩ := Named.arrived v.index C hit posa
  have live₀ : i ≤ live t₀ := (R.near a t₀ i (by rw [posa]; rfl)).resolve_right fun no => no.2 (by rw [Exec.obj,Exec.acc?,eva]; rfl)
  obtain ⟨g₀,cg₀,hg₀,atg₀,_⟩ := gate_at h t₀ (wins t₀)
  obtain ⟨c₀,mem₀,op₀,at₀⟩ : Made t₀ (wins t₀) ⟨0,0,0,0,643⟩ := (made_iff (by dsimp only; decide)).mpr (.inl ⟨rfl,by simp [Role.inHead,role,first]⟩)
  obtain ⟨k₀,hc₀⟩ := List.mem_iff_getElem?.mp mem₀
  have gate₀ : gate t₀ = ⟨0,0,0,0,644⟩ := by unfold gate Role.gate role; simp only [first]; rfl
  have kg : k₀ < g₀ := (sorted_index sorted hc₀ hg₀).1.mp (by rw [at₀,atg₀,gate₀,Spot.lt_def]; decide)
  have ki : k₀ < i := by
    by_contra! le
    obtain ⟨r',row',touch⟩ := hit
    obtain ⟨_,pc,_⟩ := touched h (v := v) row' touch
    have T' : Told v wins t₀ i := told_early R n h won steps fetch hg₀ atg₀ live₀ (.inr (by omega))
    obtain ⟨c',hc',some',pc',_⟩ := T'.slot n h row' (by rintro rfl; cases touch <;> contradiction)
    have before := (sorted_index sorted hc' hg₀).1.mpr (by omega)
    rw [atg₀] at before
    have low := slot_low (List.mem_of_getElem? hc') some' (.inr fun up => Spot.irrefl _ (Spot.trans before up))
    rw [pc'] at pc
    rcases low with a | a | a | a
    · omega
    · omega
    · rw [a] at before; exact Spot.irrefl _ before
    · rw [a.1] at pc; simp at pc
  have T₀ : Told v wins t₀ (k₀+1) := told_early R n h won steps fetch hg₀ atg₀ (by omega) (.inr kg)
  obtain ⟨r₀,row₀,valid₀,ok₀,-⟩ := T₀ k₀ (Nat.lt_succ_self _) c₀ hc₀
  have here := at_slot h v t₀ (wins t₀) hc₀ fun m' lt => T₀ m' (by omega)
  have took := slot_took n h hc₀ op₀ here valid₀
  rw [at₀] at took
  have A : Allots v wins t₀ k₀ r₀ := ⟨⟨c₀,hc₀,at₀⟩,first,fun m' lt => T₀ m' (by omega),here.2.1,took⟩
  have occ₀ : ownAt runs t₀ k₀ (if rank t₀ = 0 then 7 else 3) 0 = some (.acc ⟨bytes t.1 hand 4,.write .weak 0⟩) := by
    rw [ownAt,row₀,Option.bind_some,base_zero R K n h won steps fetch A row₀ (by omega) rfl ok₀]; rfl
  obtain ⟨e₀,pos₀⟩ := R.whole t₀ k₀ (by omega) _ _ _ occ₀
  have ev₀ := v.index.own pos₀ row₀ (by simpa [ownAt,row₀] using occ₀)
  refine ⟨e₀,t₀,k₀,_,ev₀,fun e j hj wr real at_ => word_write R n h won steps fetch hj wr real at_ (by rw [Exec.Writes,Exec.acc?,ev₀]; rfl)
    (by simp [Exec.IsInit,ev₀]) (by rw [Exec.In,Exec.fp,ev₀]; exact octet_mem.mpr ⟨rfl,by omega,by omega⟩),fun {q st x} evq plain => ?_⟩
  exact (Exec.path_plain (v.index.part.events.order ev₀ eva (.inl ki)) (.inl (by rw [Exec.tcgen05,ev₀])) (by rw [Exec.tcgen05,eva]; rfl)).trans
    (path.trans (Exec.path_plain (v.index.part.events.order evw evq (.inl gm)) (.inl (by rw [Exec.tcgen05,evw])) plain))

include K in
/-- **The loads of Tensor Memory's address return 0.** -/
theorem handle_zero : ∀ t m (c : Slot), m < live t → (tape t (wins t))[m]? = some c → c.op.isSome → c.spot.pc ∈ handles →
    (∀ m' < m, ∀ a : Slot, (tape t (wins t))[m']? = some a → a.Good (v.run t) m') →
    ∀ d, d ∈ [345,593] → (∃ w sp k a, c.call ((v.run t).st m) = some (.ld w sp k [d] a)) → ((v.run t).st (m+1)).regs d = some 0 := by
  intro t m c hm hc some' line T d _ ⟨w',sp,k,a',call⟩
  have mem := List.mem_of_getElem? hc
  have spot := handle_spot mem line
  have ne := (loads_at t (wins t)).mp ⟨c,mem,spot⟩
  have is : ∃ d', callAt t c.spot (data ((v.run t).st m)) = .ld .weak (.sp .shared) 4 [d'] (.imm (place (rank t) hand)) := by
    rw [spot]; unfold loads; split <;> exact ⟨_,rfl⟩
  obtain ⟨d',is⟩ := is
  have row := List.getElem?_eq_getElem (hm.trans_le (R.le t))
  have run := Told.ready T n h hc some' row (by rw [is]; exact h.peeked (by decide) (by decide))
  rw [call_line n h mem some',is] at call
  obtain ⟨rfl⟩ : d' = d := by injection Option.some.inj call with _ _ _ e; injection e
  rw [is] at run
  obtain ⟨cs,len,ok,eq,z⟩ := Shape.load (ls := [bytes t.1 hand 4]) (h.elems (w := 4) (m := 1) .own (by decide) (by decide) (by decide) (by decide)) run
  obtain ⟨⟨y,x⟩,rfl⟩ := List.length_eq_one_iff.mp len
  have loaded := ok _ (List.mem_singleton_self _)
  have occ : ownAt runs t m 0 0 = some (.acc ⟨bytes t.1 hand 4,.read .weak .ret y⟩) := by rw [ownAt,row,eq]; rfl
  obtain ⟨q,pos⟩ := R.whole t m hm 0 0 _ occ
  have evq := v.index.own pos row (by simpa [ownAt,row] using occ)
  obtain ⟨e₀,t₀,k₀,q₀,ev₀,all,path⟩ := stored R K n h won steps fetch hm T hc spot ne
  have fp : G.fp e₀ = G.fp q := by rw [Exec.fp,Exec.fp,ev₀,evq]; rfl
  have wv : G.wv e₀ = .num 0 := by simp [Exec.wv,Exec.acc?,ev₀,Op.mapR]
  have rv : G.rv q = y := by simp [Exec.rv,Exec.acc?,evq,Op.mapR,Op.rv?]
  have reads : G.Reads q := by rw [Exec.Reads,Exec.acc?,evq]; rfl
  have writes : G.Writes e₀ := by rw [Exec.Writes,Exec.acc?,ev₀]; rfl
  have differ : e₀ ≠ q := by rintro rfl; cases ev₀.symm.trans evq
  have cause := v.admitted.base_cause (path evq (by rw [Exec.tcgen05,evq])) (Exec.proxy_own ev₀) (Exec.proxy_own evq)
  have zero : y = .num 0 := by
    rw [← rv,← wv]
    refine v.admitted.rv_eq reads (fun l hl => ?_) fp (.inr ⟨0,8,wv,fun l hl => ?_,by positivity⟩)
    · obtain ⟨w,rf⟩ := v.admitted.wf.rf_total q l reads hl
      obtain ⟨wr,_,atW,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
      have atE : G.In e₀ l := by rw [Exec.In,fp]; exact hl
      by_cases init : G.IsInit w
      · exact (v.admitted.no_read_init rf (by simp [Exec.IsNc,evq]) init writes atE (by simp [Exec.IsInit,ev₀]) differ cause).elim
      have mem : l ∈ bytes t.1 hand 4 := by rw [Exec.In,Exec.fp,evq] at hl; exact hl
      obtain ⟨j,hj,rfl⟩ := mem_bytes.mp mem
      rwa [all w j hj wr init atW] at rf
    rw [Exec.fp,evq] at hl
    obtain ⟨j,hj,rfl⟩ := mem_bytes.mp hl
    rw [v.index.part.events.space]; rfl
  subst zero
  rw [z]
  change (Shape.fill _ [_] [x]).regs _ = some 0
  rw [Shape.loaded (List.nodup_singleton _) (j := 0) rfl rfl,show x = 0 from loaded]

end
end Lachesis.Fp4
