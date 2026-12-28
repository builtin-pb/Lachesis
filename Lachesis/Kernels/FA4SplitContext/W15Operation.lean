import Kernels.FA4SplitContext.W15Regular

/-! # Defined data and synchronization operations of the publishing warp -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Classical
open Dispatch (Location)
variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {l : Location} {y : Ev Location}
  {i k o n pc : Nat} {v : Val} {odd : Bool}

namespace Proper

theorem increment (ht : t.1.val=1) (ev : H.X.ev w = .own t (t,i) k (update c p (.num n))) :
    Proper H w := by
  have numeric : H.X.wv w = .num ((n+1)%2^32) := by
    have add : (Upd.atom (.alu (.add 32)) [1] 4).eval (.num n) = some (.num ((n+1)%2^32)) := by
      simp only [Upd.eval,AtomOp.apply,AluOp.apply,Option.some.injEq,Val.num.injEq]
      omega
    simp [Exec.wv,acc?,ev,update,add]
  have addr : ∀ l, H.X.In w l → H.X.space l = .global := by
    unfold update Tile.words at ev
    have eq : (arrayBytes c p.ℓ .counter (4*0) 4).map (some 1,·) =
        (arrayBytes c p.ℓ .counter (4*0) 4).map (some t.1.val,·) := by rw [ht]
    rw [eq] at ev
    intro l h
    rw [In,H.array_fp (x:=.counter) (o:=4*0) (n:=4) le_rfl ev] at h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rw [H.graph.space]; rfl
  refine ⟨?_,by simp [mbUpdate,upd?,acc?,ev,update],fun _ _ _ => by rw [numeric]; rfl,
    fun l h => .inl (addr l h),fun _ l h => .inl ⟨⟨_,numeric⟩,.inl (addr l h)⟩⟩
  intro op mem
  simp only [Option.mem_def,acc?,ev,update,Option.some.injEq] at mem
  subst op
  rfl


theorem adjusts (ht : t.1.val=1) (A : Adjustments H t.2.1.val (t.2.2.val/128) pc)
    (ev : H.X.ev w = .own t (t,i) k (.acc ⟨[(some 1,.wg t.2.1.val (t.2.2.val/128))],
      .rmw .weak (.wg pc ((S.prog.env t).tid%wgThreads) (S.prog.env t).wgLanes) none v⟩)) :
    Proper H w := by
  have whole : H.X.fp w = [(some 1,.wg t.2.1.val (t.2.2.val/128))] := by
    rw [fp_own ev]; rfl
  have space (l) (h : H.X.In w l) : H.X.space l = .res := by

    rw [In,whole,List.mem_singleton] at h
    subst l
    simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
    rfl
  obtain ⟨defined,free⟩ := A.valid (w:=w) (by rw [Writes,acc?,ev]; rfl)
    (by rw [In,whole]; exact .head _) (not_init_own ev)
  exact ⟨defined,by simp [mbUpdate,upd?,acc?,ev],fun hd _ => free hd,
    fun _ h => .inr (.inr (.inr (space _ h))),fun _ _ h => .inr
      ⟨by rw [Reads,acc?,ev]; rfl,.inl (space _ h)⟩⟩

theorem receive (ht : t.1.val=1)
    (ev : H.X.ev w = .own t (t,i) k
      (.acc ⟨Tile.shared t.2.1.val 2392 4,.read .weak .ret (.num n)⟩)) :
    Proper H w := by
  have no : ¬H.X.Writes w := by simp [Writes,acc?,ev,Op.writes]
  refine ⟨?_,by simp [mbUpdate,upd?,acc?,ev],fun _ h => (no h).elim,
    fun _ h => .inr (.inr (.inl (here ht ev (shared_fp ev) (by decide) (by decide) h))),
    fun h => (no h).elim⟩
  intro op mem
  simp only [Option.mem_def,acc?,ev,Option.some.injEq] at mem
  subst op; rfl


theorem store (ht : t.1.val=1)
    (ev : H.X.ev w = .own t (t,i) k (.acc ⟨Tile.shared t.2.1.val o 4,.write .weak n⟩))
    (lo : 2384 ≤ o) (hi : o+4 ≤ 2400) : Proper H w := by
  have val : H.X.wv w = .num n := by rw [wv,acc?,ev]; rfl
  refine ⟨?_,by simp [mbUpdate,upd?,acc?,ev],fun _ _ _ => by rw [val]; rfl,
    fun _ h => .inr (.inr (.inl (here ht ev (shared_fp ev) (by omega) hi h))),?_⟩
  · intro op mem
    simp only [Option.mem_def,acc?,ev,Option.some.injEq] at mem
    subst op; rfl
  intro _ l h
  rw [In,shared_fp ev] at h
  obtain ⟨j,hj,rfl⟩ := shared_byte h
  refine .inl ⟨⟨_,val⟩,.inr ⟨t.2.1.val,List.mem_map.mpr
    ⟨o+j-2384,List.mem_range.mpr (by omega),?_⟩⟩⟩
  simp only [show 2384+(o+j-2384)=o+j by omega]

theorem waiting (G : Setup H) (Q : Queries H)
    (ht : t.1.val=1) {s q}
    (ev : H.X.ev w = .own t (t,i) k
      (.acc ⟨Tile.shared t.2.1.val (offset odd) 8,.read (.strong s .cta) q v⟩)) :
    Proper H w := by
  have event : Sampled H t.2.1.val odd w := ⟨_,_,_,_,_,_,ht,rfl,ev⟩

  have no : ¬H.X.Writes w := by simp [Writes,acc?,ev,Op.writes]
  exact ⟨event.defined G Q (Tile.limits H ht).1,by simp [mbUpdate,upd?,acc?,ev],
    fun _ h => (no h).elim,fun _ h => .inr (.inr (.inl (here ht ev event.fp
      (by cases odd <;> decide) (by cases odd <;> decide) h))),fun h => (no h).elim⟩

theorem arrives (F : Frame H) (D : Domains H) (G : Setup H) (R : Returns H)
    (ht : t.1.val=1) (ev : H.X.ev w = .own t (t,i) k (publishAt t.2.1.val odd v)) :
    Proper H w := by
  have hx := (Tile.limits H ht).1
  have event : Arrived H t.2.1.val odd w := by
    have hit : (some 1,Loc.byte "__dynamic_shmem__0" (some (t.2.1.val,none)) (offset odd + 0)) ∈
        Tile.shared t.2.1.val (offset odd) 8 := List.mem_map.mpr ⟨0,by simp,rfl⟩
    unfold publishAt at ev
    rcases G.traffic _ hx odd _ hit w (.inl (by rw [Writes,acc?,ev]; rfl))
        (not_init_own ev) (by rwa [In,shared_fp ev]) with fresh|arrive|read
    · obtain ⟨_,_,_,_,he⟩ := fresh
      cases ev.symm.trans he
    · exact arrive
    obtain ⟨_,_,_,_,_,_,_,_,he⟩ := read
    cases ev.symm.trans he

  unfold publishAt at ev
  refine ⟨event.defined G hx,fun _ => event.phase F D G R hx,?_,
    fun _ h => .inr (.inr (.inl (here ht ev event.fp
      (by cases odd <;> decide) (by cases odd <;> decide) h))),?_⟩
  · intro _ _ _
    obtain ⟨z,fresh,_⟩ := G.ready _ hx odd w (.inl event)
    have value := (rank_state H.ok (mailbox G hx fresh) w (mem_arrivals.mpr event)).1
    have eq := (show H.X.rv w = v by rw [rv,acc?,ev]; rfl).symm.trans value
    rw [eq] at ev
    rw [wv,acc?,ev]
    let state := MbState.after (capacity odd).1 (H.X.rank (arrivals H t.2.1.val odd) w)
    change ((Upd.mbStep 1 0 (.mbar state)).getD (.mbar state)).owed = false
    unfold state
    rw [MbState.after_succ (capacity odd).2.1]
    rfl
  intro _ l h
  rw [In,event.fp] at h
  obtain ⟨j,hj,rfl⟩ := shared_byte h
  refine .inr ⟨by rw [Reads,acc?,ev]; rfl,.inr ⟨t.2.1.val,?_⟩⟩
  cases odd
  · exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩
  exact List.mem_map.mpr ⟨8+j,List.mem_range.mpr (by omega),by
    simp [offset,← Nat.add_assoc]⟩

end Proper
end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.Proper.arrives
#print axioms Lachesis.FA4SplitContext.W15.Proper.adjusts
