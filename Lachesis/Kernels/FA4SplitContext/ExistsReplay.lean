import Kernels.FA4SplitContext.ExistsStage
import Kernels.GatedDelta.ExistsSnapshot
import Kernels.GatedDelta.ExistsReplay
import Kernels.GatedDelta.ExistsLayout

/-! # Replaying the next workspace-map read in a stream

Apply the safety proof's map-width fact to the original admitted execution.
Its coherence-last descriptor bytes agree with the flattened stage's
snapshot. Recheck the copy in its launch and rename the checked footprints
back to the stage. -/

namespace Lachesis.FA4SplitContext
open Front

/-- The one fact about the workspace needed from the safety induction.
The launch's code decides when a descriptor is about to be read. We use its
physical bytes, after the host's allocation mapping, for the final value. -/
def MapWidths (S : Launches) : Prop :=
  ∀ runs, S.prog.Runs runs →
    ∀ {E : Type} {X : Exec (ids (Launches.Thread S) (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E},
    S.prog.Executes runs X → X.Admitted →
    ∀ t s, Run (S.prog.env t) (S.prog.env t).start (runs t) s →
    ∀ g dw sw dst src sz mb cm group,
      (S.prog.env t).code[s.pc]? = some (g,.cpBulk dw sw dst src sz mb cm group) →
      g.eval (S.prog.env t) s = some true → (∀ x, sz ≠ .bytes x) →
    ∀ a, s.val (S.prog.env t) (if sw = .sp .global then src else dst) = some a →
      (S.prog.env t).tmap a = none →
    ∀ ls, (S.prog.flat.env t).bytes (.sp .global) 128 128 a = some ls →
    ∀ bits, Ends X ls bits →
    ∀ m, (S.prog.env t).mapOf bits = some m →
    ∀ ax, m.axes.head? = some ax → ax.stride ≤ 16

end Lachesis.FA4SplitContext

namespace Lachesis.GatedDelta.Serial
open Front Front.Launches Exist
open FA4SplitContext (MapWidths)

variable {S : Launches}

private theorem inject (k : Fin S.launches.length) (mem : S.launches[k].memory = id) :
    Function.Injective (byte k) := by
  intro l l' eq
  by_cases heap : ∃ j b, l = .heap j b
  · obtain ⟨j,b,rfl⟩ := heap
    by_cases heap' : ∃ i c, l' = .heap i c
    · obtain ⟨i,c,rfl⟩ := heap'
      rw [byte_alloc, byte_alloc, mem] at eq
      exact (Prod.mk.inj eq).2
    exact (byte_inj k (fun i c h => heap' ⟨_,_,h⟩) eq.symm).2.symm
  exact (byte_inj k (fun i c h => heap ⟨_,_,h⟩) eq).2

private theorem namedBytes (t : Thread S)
    (fr : Cluster.Frame S.launches[t.1].ℓ S.launches[t.1].d)
    {m ls} (h : (S.prog.flat.env t).bytes (.sp .global) 128 128 m = some ls) :
    Uniform S.prog.flat ls := by
  rw [(fields t).2.2.2.2.2.2.2.2.2.2.1] at h
  obtain ⟨xs,hx,rfl⟩ := Option.map_eq_some_iff.mp h
  change (S.launches[t.1].ℓ.env S.launches[t.1].d t.2.1 t.2.2).bytes (.sp .global) 128 128 m = some xs at hx
  have geo := (fr.bytes t.2.1.isLt (t := t.2.2) hx).2.2
  exact uniform_byte ⟨_,fun l hl => (geo l hl).width S.launches[t.1].d⟩

private theorem stepBeforeGate (e : Env Reg Loc) (j : Launched) (s : TState Reg) (told pick)
    (dw sw dst src sz mb group) :
    Instr.step (late j e) s told pick (.cpBulk dw sw dst src sz mb none group) =
    Instr.step e s told pick (.cpBulk dw sw dst src sz mb none group) := by
  unfold late
  split <;> rfl

private theorem mapFits (t : Thread S)
    (fr : Cluster.Frame S.launches[t.1].ℓ S.launches[t.1].d)
    (plain : S.launches[t.1].multi = []) (memid : S.launches[t.1].memory = id)
    {s z : TState Reg} {r dw sw dst src sz mb group told pick m}
    (step : Instr.step (S.prog.flat.env t) s told pick (.cpBulk dw sw dst src sz mb none group) = some (r,z))
    (box : ∀ x, sz ≠ .bytes x)
    (at_ : s.val (S.prog.flat.env t) (if sw = .sp .global then src else dst) = some m)
    (mem : (S.prog.flat.env t).tmap m = none)
    (width : ∀ v, told.unit 0 0 = .num v → ∀ b, (S.prog.env t).mapOf v = some b →
      ∀ ax, b.axes.head? = some ax → ax.stride ≤ 16) : UnitFits S.prog.flat r := by
  obtain ⟨flat,ren⟩ := flat_env t
  have lateRen : Pair.Renames (byte t.1) (late S.launches[t.1] ((own S.launches[t.1]).env t.2)).pair
      (S.prog.flat.env t).pair := by
    unfold late
    split <;> exact ren
  rw [flat, Rename.step_map lateRen, stepBeforeGate, own_plain plain] at step
  obtain ⟨⟨u,y⟩,made,eq⟩ := Option.map_eq_some_iff.mp step
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rw [(fields t).2.2.2.2.2.2.2.2.2.2.2.2] at at_
  have hmem : (S.launches[t.1].ℓ.env S.launches[t.1].d t.2.1 t.2.2).tmap m = none := by
    rw [flat] at mem
    unfold late at mem
    split at mem <;> exact mem
  have hwidth : ∀ v, told.unit 0 0 = .num v → ∀ b, S.launches[t.1].ℓ.mapOf v = some b →
      ∀ ax, b.axes.head? = some ax → ax.stride ≤ 16 := by
    rw [env_own t] at width
    unfold late at width
    split at width <;> exact width
  have layout := Cluster.mapWork fr t.2.1.isLt (t := t.2.2) made box at_ hmem hwidth
  constructor
  · intro x hx _
    obtain ⟨bs,hbs,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨us,hu,rfl⟩ := List.mem_map.mp hbs
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,geo⟩ := (layout _ hu _ hb).1
    exact uniform_byte ⟨_,fun l hl => (geo l hl).width S.launches[t.1].d⟩
  · intro x hx hw
    obtain ⟨bs,hbs,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨us,hu,rfl⟩ := List.mem_map.mp hbs
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact ((layout _ hu _ hb).2 hw).map (inject _ memid)

variable {A : Set (Thread S)} (H : Hosted S.prog) (widths : MapWidths S)
    (a : Cut (gate S.prog.flat A)) (st : Staged S.prog A a.toPrefix) (t : Thread S)
    (fr : Cluster.Frame S.launches[t.1].ℓ S.launches[t.1].d)

include H widths st fr in
private theorem currentWidth {g dw sw dst src sz mb cm group m ls v}
    (line : (S.prog.flat.env t).code[(a.s t).pc]? = some (g,.cpBulk dw sw dst src sz mb cm group))
    (on_ : g.eval (S.prog.flat.env t) (a.s t) = some true) (box : ∀ x, sz ≠ .bytes x)
    (at_ : (a.s t).val (S.prog.flat.env t) (if sw = .sp .global then src else dst) = some m)
    (mem : (S.prog.flat.env t).tmap m = none) (bytes : (S.prog.flat.env t).bytes (.sp .global) 128 128 m = some ls)
    (read : Mem.Read S.prog.flat.space a.memory ls (.num v)) :
    ∀ b, (S.prog.env t).mapOf v = some b → ∀ ax, b.axes.head? = some ax → ax.stride ≤ 16 := by
  obtain ⟨rs,_,run,runs,X,hx,flat,adm⟩ := st.sound H a.ok
  have ended : Ends X ls v := by
    unfold Ends
    rw [flat.returns,flat.writes,flat.in_,flat.co]
    exact Snapshot.ends (G := Realizable.byRank a.full a.rank) a.snapshot (fun _ _ => Iff.rfl)
      (fun _ hw => a.proper hw) (namedBytes t fr bytes) read
  simp only [Prog.flat, Rename.eval, Rename.val] at on_ at_
  exact widths rs runs (X := X) hx adm t _ (run t) _ _ _ _ _ _ _ _ _ line on_ box m at_ mem ls bytes v ended

/-- A record that uses a descriptor in memory fixes the active opcode
and the descriptor operand, regardless of the response it received. -/
private theorem activeMap {L : Type} {e : Env Reg L} {s z r} (hv : Valid e s r z) (hu : ¬NamesPlaced r) :
    ∃ g dw sw dst src sz mb cm group m,
      e.code[s.pc]? = some (g,.cpBulk dw sw dst src sz mb cm group) ∧ g.eval e s = some true ∧
      (∀ x, sz ≠ .bytes x) ∧ s.val e (if sw = .sp .global then src else dst) = some m ∧ e.tmap m = none := by
  unfold NamesPlaced at hu
  push Not at hu
  obtain ⟨u,hu,x,hx,m,hm⟩ := hu
  obtain ⟨_,_,_,_,_,_,_,_,_,line,rest⟩ := (Realizable.unit_facts hv hu).2.2.2 x hx m hm
  unfold Valid at hv
  rw [line] at hv
  rcases post_of_step hv with ⟨yes,_⟩ | ⟨_,rfl,_⟩
  · exact ⟨_,_,_,_,_,_,_,_,_,_,line,yes,rest⟩
  · cases hu

private theorem stillPlaced {L : Type} {e : Env Reg L} {s z z' r u}
    (hv : Valid e s r z) (hu : Valid e s u z') (hr : NamesPlaced r) : NamesPlaced u := by
  by_contra no
  obtain ⟨_,_,_,_,_,_,_,_,_,_,line,on_,box,at_,mem⟩ := activeMap hu no
  unfold Valid at hv
  rw [line] at hv
  rcases post_of_step hv with ⟨_,_,_,step⟩ | ⟨off,_⟩
  · obtain ⟨ne,read⟩ := bulk_reads_map step box at_ mem
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨_,_,rfl⟩ := read u hu
    exact hr _ hu _ List.mem_cons_self _ rfl
  · rw [off] at on_
    contradiction

include H widths st fr in
private theorem replay (plain : S.launches[t.1].multi = []) (memid : S.launches[t.1].memory = id)
    {g i r z}
    (line : ((gate S.prog.flat A).env t).code[(a.s t).pc]? = some (g,i))
    (off : g.eval ((gate S.prog.flat A).env t) (a.s t) = some false ∨ independent i)
    (choice : Valid ((gate S.prog.flat A).env t) (a.s t) r z) :
    ∃ u y, Valid ((gate S.prog.flat A).env t) (a.s t) u y ∧ UnitFits (gate S.prog.flat A) u ∧
      Exist.Serial S.prog.flat.space a.memory u ∧ y.meets = (a.s t).meets ∧ y.clu = (a.s t).clu ∧
      (∀ l o w, Ev.meet l o w ∉ u.own.flatten) ∧
      (∀ n, Ev.issue (.tryCancel n) ∈ u.own.flatten → n = 0) ∧ Ev.launchDependents false ∉ u.own.flatten := by
  by_cases placed : NamesPlaced r
  · obtain ⟨u,y,v,rest⟩ := Single.replay S.prog.flat.space a.memory 0 (fun no _ _ _ _ _ _ h => a.fit.reduces t no _ _ _ _ _ _ _ (List.mem_of_getElem? (h ▸ line))) line off choice placed
    exact ⟨_,_,v,UnitFits.placed a.fit v (stillPlaced choice v placed),rest⟩
  obtain ⟨_,dw,sw,dst,src,sz,mb,cm,group,m,hl,on_,box,at_,mem⟩ := activeMap choice placed
  obtain rfl := (a.next t).2 _ _ _ _ _ _ _ _ _ hl
  unfold Valid at choice
  rw [hl] at choice
  rcases post_of_step choice with ⟨_,_,_,step⟩ | ⟨off,_⟩
  swap
  · rw [off] at on_
    contradiction
  obtain ⟨b,c,_,_,lm,hb,hc,_,_,there,no,_⟩ := bulk_units step
  have ea : (if sw = .sp .global then c else b) = m := by
    split at at_ <;> simp_all only [↓reduceIte,Option.some.injEq]
  rw [ea] at there no
  obtain ⟨ls,hs⟩ := Option.ne_none_iff_exists'.mp (show lm ≠ none from fun h => no h box mem)
  have bytes := (there ls hs).1
  obtain ⟨v,read⟩ := Mem.read_exists S.prog.flat.space a.memory ls
  obtain ⟨reply,hv,ok⟩ := Single.mappedCopy (fail := 0) step box at_ mem bytes read
  obtain ⟨u,y,made,valid,rest⟩ := Single.accepted hl on_ ok
  have live : t ∈ A := (gate_line hl).2.resolve_right (by rintro ⟨_,_,_,_,e⟩; cases e)
  rw [gate_env live] at hl on_ at_ mem bytes made
  have layout := mapFits t fr plain memid made box at_ mem (by
    intro n hn
    rw [hv] at hn
    rw [hn] at read
    exact currentWidth H widths a st t fr hl on_ box at_ mem bytes read)
  exact ⟨_,_,valid,layout,rest⟩

include H widths in
theorem keep (geo : ∀ t : Thread S, Cluster.Frame S.launches[t.1].ℓ S.launches[t.1].d ∧
    S.launches[t.1].multi = [] ∧ S.launches[t.1].memory = id) (A : Set (Thread S)) :
    Invariant (Staged S.prog A) := by
  constructor
  · intro a st t g i line off r z hv
    obtain ⟨fr,plain,memid⟩ := geo t
    obtain ⟨u,y,v,layout,scan,mt,cl,met,failed,called⟩ := replay H widths a st t fr plain memid line off hv
    have cancel : S.prog.answer 0 = some none := by
      have h := Nat.zero_lt_of_lt t.1.isLt
      simp only [Launches.prog]
      rw [show bits 0 65 63 = 0 from rfl]
      simp [List.getElem?_eq_getElem h, clcAnswer]
    obtain ⟨w,group,_,done⟩ := one (a := a) (t := t) a.fit v layout scan mt cl met
      (a.fit.ordinary line off v) (by intro n hn; rw [failed _ hn]; exact cancel) called
    exact ⟨w,⟨t,by rw [group]; simp⟩,done,st.wave w⟩
  · exact fun _ st _ w => st.wave w

end Lachesis.GatedDelta.Serial
