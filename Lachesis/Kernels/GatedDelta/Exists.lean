import Kernels.GatedDelta.ExistsMaps
import Kernels.GatedDelta.ExistsSnapshot
import Kernels.GatedDelta.ExistsBasis
import Kernels.GatedDelta.ExistsOne
import Kernels.GatedDelta.ExistsReplay
import Kernels.GatedDelta.ExistsLayout

/-! # A complete execution for a launch with workspace maps

At a copy, read the map from the latest writes of the serial prefix.
It has a legal element width by the same map invariant used for safety.
Only this width is needed to establish the footprint for replay. Then the
thread meets and stops exactly as in the serial construction.

* `ExistsBasis` supplies launch geometry and static opcode checks.
* `ExistsSnapshot` connects coherence-last bytes to the running memory.
* `ExistsReplay` selects the replies to the descriptor and data reads.
* `ExistsLayout` checks the footprint for the descriptor actually read.
* `ExistsPrefix`, `ExistsWave`, `ExistsOne` carry checked footprints
  through the scheduling proof of `Proofs.Exist`, using `ExistsLift`
  to recheck that proof on these records. -/

namespace Lachesis.GatedDelta
open Front

namespace Serial
open Exist

variable {k : KLaunch} {d : KDecoded} (h : Setup k d) (widths : MapWidths k d)
  (a : Cut (k.prog d)) (t : Thread k)

include h widths in
theorem width {g dw sw dst src sz mb cm group m ls v}
    (line : (env k d t).code[(a.s t).pc]? = some (g,.cpBulk dw sw dst src sz mb cm group))
    (on_ : g.eval (env k d t) (a.s t) = some true) (box : ∀ x, sz ≠ .bytes x)
    (at_ : (a.s t).val (env k d t) (if sw = .sp .global then src else dst) = some m)
    (mem : (env k d t).tmap m = none) (bytes : (env k d t).bytes (.sp .global) 128 128 m = some ls)
    (read : Mem.Read (k.prog d).space a.memory ls (.num v)) :
    ∀ b, k.mapOf v = some b → ∀ ax, b.axes.head? = some ax → ax.stride ≤ 16 := by
  let X := Realizable.byRank a.full a.rank
  have admitted : X.Admitted := Gen.admitted (G := X) a.executes (a.serial a.ok)
  have ended : Ends X ls v := by
    apply Snapshot.ends (G := X) a.snapshot (fun _ _ => Iff.rfl) (fun _ hw => a.proper hw) _ read
    have hs := (h.serialFrame.bytes t.1.isLt (t := t.2) bytes).2.2
    exact ⟨_,fun l hl => (hs l hl).width d⟩
  exact widths _ a.runs (X := X) a.executes admitted t _ (a.run t) _ _ _ _ _ _ _ _ _ line on_ box m at_ mem ls bytes v ended

/-- A record that uses a descriptor in memory fixes the active opcode
and the descriptor operand, regardless of the response it received. -/
private theorem activeMap {e : Env Reg Loc} {s z r} (hv : Valid e s r z) (hu : ¬NamesPlaced r) :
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

private theorem stillPlaced {e : Env Reg Loc} {s z z' r u}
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

include h widths in
private theorem replay {g i r z}
    (line : (env k d t).code[(a.s t).pc]? = some (g,i))
    (off : g.eval (env k d t) (a.s t) = some false ∨ independent i)
    (choice : Valid (env k d t) (a.s t) r z) :
    ∃ u y, Valid (env k d t) (a.s t) u y ∧ UnitFits (k.prog d) u ∧
      Exist.Serial (k.prog d).space a.memory u ∧ y.meets = (a.s t).meets ∧ y.clu = (a.s t).clu ∧
      (∀ l o w, Ev.meet l o w ∉ u.own.flatten) ∧
      (∀ n, Ev.issue (.tryCancel n) ∈ u.own.flatten → n = 0) ∧ Ev.launchDependents false ∉ u.own.flatten := by
  by_cases placed : NamesPlaced r
  · obtain ⟨u,y,v,rest⟩ := Single.replay (k.prog d).space a.memory 0 (fun no _ _ _ _ _ _ h => a.fit.reduces t no _ _ _ _ _ _ _ (List.mem_of_getElem? (h ▸ line))) line off choice placed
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
  obtain ⟨v,read⟩ := Mem.read_exists (k.prog d).space a.memory ls
  obtain ⟨reply,hv,ok⟩ := Single.mappedCopy (fail := 0) step box at_ mem bytes read
  obtain ⟨u,y,made,valid,rest⟩ := Single.accepted hl on_ ok
  have layout := Cluster.mapWork h.serialFrame t.1.isLt (t := t.2) made box at_ mem (by
    intro n hn
    rw [hv] at hn
    rw [hn] at read
    exact width h widths a t hl on_ box at_ mem bytes read)
  refine ⟨_,_,valid,⟨?_,?_⟩,rest⟩
  · intro x hx _
    obtain ⟨bs,hbs,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨w,geo⟩ := (layout _ hbs _ hx).1
    exact ⟨_,fun l hl => (geo l hl).width d⟩
  · intro x hx
    obtain ⟨bs,hbs,hx⟩ := List.mem_flatten.mp hx
    exact (layout _ hbs _ hx).2

include h widths in
theorem complete (safe : (k.prog d).Safe) : Realizable (k.prog d) := by
  have keep : Invariant (P := k.prog d) (fun _ => True) := by
    constructor
    · intro a _ t g i line off r z hv
      obtain ⟨u,y,v,layout,scan,mt,cl,met,failed,called⟩ := replay h widths a t line off hv
      obtain ⟨w,group,_,done⟩ := one (a := a) (t := t) a.fit v layout scan mt cl met
        (a.fit.ordinary line off v) (by intro n hn; rw [failed _ hn]; rfl) called
      exact ⟨w,⟨t,by rw [group]; simp⟩,done,trivial⟩
    · exact fun _ _ _ _ => trivial
  have maps : PlacedMaps (k.prog d) := by
    intro _ _ _ _ _ _ t s _
    exact ⟨h.noProxy t s, fun _ _ _ _ _ _ _ _ _ => h.oneDest (s := s)⟩
  obtain ⟨s₀,_⟩ := stopCut_nil h.basis (maps.placed _ (nothing_answers h.basis))
  obtain ⟨s,_,last⟩ := keep.maximal maps s₀ trivial safe.parts.1 (stopCut_bound safe)
  exact SerialRealizable.admitted
    ((stopCut_end safe.parts.1 last (protection_of_safe safe s.prefix)).resolve_right safe.2)

end Serial

/-- Safety and the width of each current workspace map give a complete
admitted execution, including the reads of the maps themselves. -/
theorem realizable_of {k : KLaunch} {d : KDecoded} (h : Setup k d) (widths : MapWidths k d)
    (safe : (k.prog d).Safe) : Realizable (k.prog d) :=
  Serial.complete h widths safe

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.realizable_of
