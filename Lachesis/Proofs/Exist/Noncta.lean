import Proofs.Exist.Frontier
import Proofs.Exist.TailBatch

/-!
# A full warp with no CTA barrier duty

Before the internal waits finish the warp can issue work in Tensor
Memory. Its round, hand-over byte and allocator states survive that
work. A warp that was unable to return stays so if other stalled warps
take units while reaching their own waits.
-/

namespace Lachesis.Exist.Frontier

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} {a : Cut P} (F : Frontier a)

private theorem preserved {M N : Mem L} {us : List Th}
    (keep : ∀ l, ¬Cell P l → (∀ u ∈ us, l ≠ a.slot u) → N l = M l) :
    Retains P ∅ M N ∧ Retains P ∅ N M := by
  have eq (l) (h : Stable P l ∨ Allocator P l) : N l = M l := by
    apply keep
    · rcases h with stable|alloc
      · exact fun c => a.fit.separate stable (.inl c)
      · unfold Cell; simp [a.fit.alloc alloc]
    intro u _ e
    subst l
    exact h.elim (a.fit.meeting u _ _).2 (fun h => (a.fit.meeting u _ _).1 (.inr h))
  exact ⟨⟨fun l hl => eq l (.inl (hl.resolve_left id)),
          .same fun l h => eq l (.inr h)⟩,
         ⟨fun l hl => (eq l (.inl (hl.resolve_left id))).symm,
          .same fun l h => (eq l (.inr h)).symm⟩⟩

theorem noncta (geo : Basis P) (hc : Counts P) (good : ∀ u ∈ F.crew, F.Good u)
    {t : Th} (ht : t ∈ F.crew) (full : F.Full t)
    (other : ∀ b k wait, F.duty t ≠ .cta b k wait)
    (start : ∀ M : Mem L, (M (a.slot t)).2 = .arrived 0 → F.Synced (F.lanes t) M) :
    (Grows a ∨ Faults a) ∨ Parked a F.offers {u | u ∈ F.lanes t} {a.slot t} := by
  have active (u) (hu : u ∈ F.lanes t) := (F.mem.mp hu).1
  have duty (u) (hu : u ∈ F.lanes t) :
      F.duty t = F.duty u := (F.uniform hc ht (active u hu) (F.slot t u hu).symm (good t ht)).2.2
  obtain ⟨all,led⟩ := F.full full
  obtain ⟨lead,hl,unique⟩ : ∃ v ∈ F.lanes t, F.duty t ≠ .immediate → ∀ u ∈ F.lanes t, (P.env u).leads = true ↔ u = v := by
    by_cases h : F.duty t = .immediate
    · exact ⟨t,F.self ht,fun no => (no h).elim⟩
    · obtain ⟨v,hv,one⟩ := (led ((F.present _ ht).whole (.inl h))).1
      exact ⟨v,hv,fun _ => one⟩
  have peers (u) (hu : u ∈ F.lanes t) := (peers_same (F.slot t u hu)).trans full
  have decideTail {N : Mem L} (typed : Typed P N) {xs : Timeline Th L}
      (on_ : ∀ u ∈ F.lanes t, (N (a.slot u)).2 = .arrived ((P.env u).peers (a.mask u)) ∧
        Lane.Tail P (P.env u) (a.s u) (F.After u (Timeline.column xs u)) (F.duty u)) :=
    Lane.tails geo typed _ (F.nodup t) (F.slot t) peers lead hl unique
      ((on_ _ (F.self ht)).1.trans (congrArg Val.arrived full)) other
      (fun u => F.After u (Timeline.column xs u))
      (fun u hu => (duty _ hu).symm ▸ (on_ _ hu).2)
  have init : (a.memory (a.slot t)).2 = .arrived 0 := by rw [a.fresh_value (F.present _ ht).named]
  by_cases yes : Lane.Ready a t lead a.memory (F.duty t)
  · obtain ⟨xs,scan,keep,on_,off⟩ := start _ init
    obtain ⟨ret,back⟩ := preserved keep
    have typed := ret.less.typed a.typed
    obtain ⟨ys,scan',bar,inside,out⟩ := (decideTail typed on_).1 (yes.before typed back)
    left
    apply F.finish geo hc (us := F.lanes t) (List.ne_nil_of_mem (F.self ht)) active
      (fun u hu v hv eq => F.mem.mpr ⟨hv,eq.symm.trans (F.slot t u hu)⟩)
      (fun u hu _ => F.whole full u hu) (xs ++ ys)
    · rw [Timeline.events_append]
      exact scan.append scan'
    · intro c b
      obtain ⟨s,eq,h⟩ := a.credit c b
      rw [Timeline.events_append,List.foldl_append]
      refine ⟨s,bar c b s ?_,h⟩
      rw [keep _ (fun h => (geo.bar c b).1 (.inl h)) (fun u _ => Ne.symm (geo.meet_bar u _ _ c b)),eq]
    · intro u hu
      obtain ⟨ys,hp,hcol⟩ := inside u hu
      rw [Timeline.column_append,hcol]
      exact hp.served
    · intro u hu
      rw [Timeline.column_append,off _ hu,out _ hu]
      rfl
  · right
    constructor
    · intro l hl
      obtain rfl := Set.mem_singleton_iff.mp hl
      exact geo.meeting t _ _
    intro M ret
    obtain ⟨xs,scan,keep,on_,off⟩ := start M ((congrArg Prod.snd (ret.keep _ (.inl rfl))).trans init)
    let N := (Timeline.events xs).foldl Effect.advance M
    have same := (preserved keep).1
    have back := (ret.mono (Set.empty_subset _)).trans same
    have no : ¬Lane.Ready a t lead N (F.duty t) := fun h => yes (h.before a.typed back)
    obtain ⟨ys,scan',less,kept,wait,out⟩ := (decideTail (back.less.typed a.typed) on_).2 no
    refine ⟨xs ++ ys,?_⟩
    dsimp only
    rw [Timeline.events_append,List.foldl_append]
    refine ⟨scan.append scan',same.less.trans less,?_,?_,?_⟩
    · intro l hl hn
      exact (kept _ hn).trans <| keep l (fun h => hn (.inl h))
        (fun u hu he => hl (he.trans (F.slot t u hu)))
    · intro u hu
      obtain ⟨zs,i,hp,hcol,blocked⟩ := wait _ hu
      rw [Timeline.column_append,hcol]
      exact hp.park blocked
    · intro u hu
      rw [Timeline.column_append,off _ hu,out _ hu]
      rfl

end Lachesis.Exist.Frontier
