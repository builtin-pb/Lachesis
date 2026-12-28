import Kernels.SpeculativeTree.ChunkSlotTimes

/-! # A scheduled writer for each cell

The reader later supplies its own barrier and receives every earlier
position at the chosen writer. On the broadcast store, lane zero of
the producing warp witnesses existence. -/
namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing)
open FinalShared (dynName)
variable {S : Launches} {x : Batch} {t : S.Thread} {p : Plan} {s i j v c y k : Nat}
    {w : Cell} {d : Trace} {a : CoarseStage.Trace} {r : Record} {op : Record → Prop}
    {rs : List (Nat × Record)} {u : Told} {l : LaneScan} {q : WarpScan} {g : Reduction}

def Placed (x : Batch) (t : S.Thread) (p : Plan) (s : Nat) (w : Cell) (v : Nat) :=
  ∃ i r, (i,r) ∈ p.events ∧ Window x t p s i ∧
    ∃ j : Nat, (r.own[0]?).bind (·[j]?) = some (.acc ⟨w.fp t,.write .weak v⟩)

namespace Placed

theorem earlier (h : Placed x t p s w v) : Placed x t (p.add k op rs) s w v := by
  obtain ⟨i,r,hr,hp,e⟩ := h
  exact ⟨i,r,Plan.mem_add.mpr (.inl hr),hp.earlier,e⟩

theorem coarse (h : Placed x t (coarsePlan d.coarse x t) s w v) :
    Placed x t (d.plan x t) s w v := by
  apply earlier
  simp only [Trace.beforeExit]
  cases crossing x t.2.1.val
  · exact h.earlier
  · simp only [fallbackPlan,proposed,Detail.beforeMin,compared,scanned,reduced]
    split <;> repeat' apply earlier
    all_goals exact h

theorem after (hc : crossing x t.2.1.val = some c)
    (h : Placed x t
      (proposed (d.detail.beforeMin (coarsePlan d.coarse x t) x t c d.y)
        x t c d.detail.proposals) s w v) :
    Placed x t (d.plan x t) s w v := by
  apply earlier
  simp only [Trace.beforeExit,hc,fallbackPlan]
  split
  · exact h.earlier.earlier
  · exact h.earlier

theorem copy (fit : a.Fits x t) (hc : t.2.2.val < x.chunks) (hs : s < 3) :
    Placed x t (coarsePlan a x t) 0 (.copy s t.2.2.val) (CoarseStage.plane x t.2.1.val s t.2.2.val) := by
  have send (j : Nat) (hj : j < 65)
      (part : ∀ z ∈ CoarseStage.copyPair x t s j, z ∈ CoarseStage.setup x t) :
      Placed x t (coarsePlan a x t) 0 (.copy s t.2.2.val) (CoarseStage.plane x t.2.1.val s t.2.2.val) :=
    ⟨j+1,_,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (part _ (List.mem_cons_of_mem _ List.mem_cons_self)))),Window.copy fit hc hj,0,rfl⟩
  interval_cases s
  · apply send 57 (by decide)
    intro z hz; simp only [CoarseStage.setup,ite_eq_left hc,List.mem_append]; tauto
  · apply send 61 (by decide)
    intro z hz; simp only [CoarseStage.setup,ite_eq_left hc,List.mem_append]; tauto
  · apply send 64 (by decide)
    intro z hz; simp only [CoarseStage.setup,ite_eq_left hc,List.mem_append]; tauto

private theorem publication (hz : t.2.2.val = 0)
    (h : (i,r) ∈ CoarseStage.posted x t a.y (a.second-4)) :
    (i,r) ∈ (coarsePlan a x t).events := by
  simp only [coarsePlan,CoarseStage.Trace.events,hz,↓reduceIte,List.mem_append]
  tauto

theorem publish (fit : a.Fits x t) (hz : t.2.2.val = 0) (hv : x.vocab ≤ 2097152) :
    let b := t.2.1.val
    let c := CoarseStage.limit x b
    let p := coarsePlan a x t
    Placed x t p 1 (.scalar 0) a.y ∧
    Placed x t p 1 (.scalar 1) (CoarseStage.pref x b c) ∧
    Placed x t p 1 (.scalar 2) ((crossing x b).getD (2^32-1)) ∧
    Placed x t p 1 (.word 2048) x.vocab ∧
    Placed x t p 1 (.word 2052) (CoarseStage.best x b c) := by
  intro b c p
  have z := best_cases x b c
  have hv' : x.vocab < 2^32 := by omega
  have hz' : CoarseStage.best x b c < 2^32 := by omega
  have m := publication (a:=a) (x:=x) hz (List.mem_cons_self)
  refine ⟨⟨_,_,publication hz (List.mem_cons_of_mem _ List.mem_cons_self),
    Window.publish fit hz (by decide : 1 < 4),0,rfl⟩,
    ⟨_,_,publication hz (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    Window.publish fit hz (by decide : 2 < 4),0,rfl⟩,
    ⟨_,_,publication hz (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
    Window.publish fit hz (by decide : 3 < 4),0,rfl⟩,
    ⟨_,_,m,Window.publish fit hz (by decide : 0 < 4),0,?_⟩,
    ⟨_,_,m,Window.publish fit hz (by decide : 0 < 4),1,?_⟩⟩
  · exact congrArg (fun v => some (Ev.acc (L:=Location)
      ⟨Cell.fp t (.word 2048),.write .weak v⟩)) (Nat.mod_eq_of_lt hv')
  · exact congrArg (fun v => some (Ev.acc (L:=Location)
      ⟨Cell.fp t (.word 2052),.write .weak v⟩)) (Nat.mod_eq_of_lt hz')

theorem sum (hc : crossing x t.2.1.val = some c) (hz : t.2.2.val%32 = 0) :
    Placed x t (reduced (coarsePlan a x t) x t c y g u) 2
      (.word (32+4*(t.2.2.val/32))) (warpSum x t.2.1.val c (t.2.2.val/32)) := by
  refine ⟨_,FinalShared.write (S:=S) t dynName (32+4*(t.2.2.val/32)) (warpSum x t.2.1.val c (t.2.2.val/32)),?_,Window.sum hc,0,?_⟩
  · apply Plan.mem_add.mpr
    left
    apply Plan.mem_add.mpr
    left
    apply Plan.mem_add.mpr
    right
    refine ⟨_,?_,rfl⟩
    apply List.mem_append_right
    apply List.mem_append_left
    apply List.mem_append_right
    rw [publishWarp,ite_eq_left hz]
    exact List.mem_cons_self
  rfl

theorem total (hc : crossing x t.2.1.val = some c) (hz : t.2.2.val = 0) :
    Placed x t (reduced p x t c y g u) 3 (.word 2060)
      (chunkSum (Chunk.weights x t.2.1.val) c) := by
  refine ⟨_,FinalShared.write (S:=S) t dynName 2060 (chunkSum (Chunk.weights x t.2.1.val) c),?_,Window.total hc hz,0,?_⟩
  · apply Plan.mem_add.mpr
    left
    apply Plan.mem_add.mpr
    right
    refine ⟨43,?_,rfl⟩
    simp only [totalEvents,ite_eq_left hz]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  rfl

theorem warp (hc : crossing x t.2.1.val = some c) :
    Placed x t (scanned (reduced p x t c y g u) x t c l q) 4
      (.word (4*(t.2.2.val/32))) (warps x t.2.1.val c (t.2.2.val/32)) := by
  refine ⟨_,_,Plan.mem_add.mpr (.inl (Plan.mem_add.mpr (.inl (Plan.mem_add.mpr
    (.inr ⟨55,LaneScan.mem.mpr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))),rfl⟩))))),
    Window.lane hc,0,rfl⟩

theorem carry (hc : crossing x t.2.1.val = some c) (ht : t.2.2.val < 32) :
    Placed x t (scanned p x t c l q) 5 (.word (4*t.2.2.val))
      (down (warps x t.2.1.val c) 5 t.2.2.val) :=
  ⟨_,_,Plan.mem_add.mpr (.inl (Plan.mem_add.mpr
    (.inr ⟨51,WarpScan.mem.mpr (.inl ⟨ht,.inr (.inr (.inr ⟨rfl,rfl⟩))⟩),rfl⟩))),
    Window.warp hc ht,0,rfl⟩

theorem flag {v : Told} (hc : crossing x t.2.1.val = some c) :
    Placed x t (compared (scanned p x t c l q) x t c u v) 6 (.flag t.2.2.val)
      (back x t.2.1.val c t.2.2.val) :=
  ⟨_,_,Plan.mem_add.mpr (.inl (Plan.mem_add.mpr
    (.inr ⟨19,List.mem_cons_self,rfl⟩))),Window.flag hc,0,rfl⟩

theorem latest {f : Candidate} {e : Proposals} (hc : crossing x t.2.1.val = some c)
    (miss : index x t.2.1.val = x.vocab) (hz : t.2.2.val%32 = 0) :
    Placed x t (fallbackPlan (proposed p x t c e) x t c f u) 9
      (.word (32+4*(t.2.2.val/32))) (warpLatest x t.2.1.val c (t.2.2.val/32)) := by
  refine ⟨_,FinalShared.write (S:=S) t dynName (32+4*(t.2.2.val/32)) (warpLatest x t.2.1.val c (t.2.2.val/32)),?_,Window.candidate hc miss,0,?_⟩
  · rw [fallbackPlan,ite_eq_left miss]
    apply Plan.mem_add.mpr
    left
    apply Plan.mem_add.mpr
    right
    refine ⟨13,?_,rfl⟩
    apply List.mem_append_left
    apply List.mem_append_right
    rw [publishWarp,ite_eq_left hz]
    exact List.mem_cons_self
  rfl

theorem maximum {f : Candidate} (hc : crossing x t.2.1.val = some c)
    (miss : index x t.2.1.val = x.vocab) (hz : t.2.2.val = 0) :
    Placed x t (fallbackPlan p x t c f u) 10 (.word 2052) (CoarseStage.best x t.2.1.val (c+1)) := by
  refine ⟨_,FinalShared.write (S:=S) t dynName 2052 (CoarseStage.best x t.2.1.val (c+1)),?_,Window.maximum hc miss hz,0,?_⟩
  · rw [fallbackPlan,ite_eq_left miss]
    apply Plan.mem_add.mpr
    right
    refine ⟨43,?_,rfl⟩
    simp only [maximumEvents,ite_eq_left hz]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  rfl

end Placed
end Lachesis.SpeculativeTree.Fine
