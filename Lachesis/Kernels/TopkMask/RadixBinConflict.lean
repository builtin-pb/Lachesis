import Kernels.TopkMask.RadixRole
import Kernels.TopkMask.RadixGlobalBin
import Kernels.TopkMask.RangeClear

/-! # No race on a global histogram word

Exactly one block issues intermediate clears. Its lane is determined
by the offset. The successful reset has a unique issuing block as
well. At an add position all concurrent writes are GPU-scope atomics. -/

namespace Lachesis.TopkMask.Radix
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {F : ∀ t, (T t).Finish} {κ : Fin S.launches.length} {g u s N i d n m j k : Nat}
  {D : Schedule H.X} {e f : H.E} {t v : S.Thread} {op op' : Op Empty .thread}
  {x : Ev (Option Nat × Loc)}

private theorem BinLane.first (h : BinLane κ g u t) (p : BinLane κ g u v)
    (ht : t.2.1.val%3 = 0) (hv : v.2.1.val%3 = 0) : t = v := by
  have := h.group
  have := p.group
  exact History.thread_inj _ (h.launch.trans p.launch.symm) (by omega) (h.lane.trans p.lane.symm)

theorem Clear.unique (a : Clear T κ g u s n e) (b : Clear T κ g u s m f)
    (same : n = m) : e = f := by
  cases a with
  | @digit t i d _ r ht lead _ left =>
    have hd := left.hd
    cases b with
    | @digit v i' d' _ r' hv other _ right =>
      have hd' := right.hd
      obtain rfl : t = v := ht.first hv lead other
      obtain rfl : i = i' := by omega
      obtain rfl : d = d' := by omega
      exact left.clear_same right
    | @copy v i' _ r' hv other _ right =>
      obtain rfl : t = v := ht.first hv lead other
      obtain rfl : i = i' := by omega
      exact (r'.copied r.ordinary).elim
  | @copy t i _ r ht lead _ left =>
    cases b with
    | @digit v i' d' _ r' hv other _ right =>
      have hd' := right.hd
      obtain rfl : t = v := ht.first hv lead other
      obtain rfl : i = i' := by omega
      exact (r.copied r'.ordinary).elim
    | @copy v i' _ r' hv other _ right =>
      obtain rfl : t = v := ht.first hv lead other
      obtain rfl : i = i' := by omega
      exact left.clear_same right

private theorem BinLane.published {r : Row (T t) i} (h : BinLane κ g u t)
    (step : r.At d 2 442 e x) :
    ∃ q k n v, H.X.ev e = .own t q k (.acc ⟨Team.raw κ.val g i d u,
      .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [n] 4) (some .ret) v⟩) := by
  have member := Lane.mem_flat step.own
  have shape := ((r.data d).published_only step.hit).2.2.2
  rw [shape] at member
  have raw : stateWord t (Scan.offset t ((4*i+d)%3)) = Team.raw κ.val g i d u := by
    unfold stateWord Scan.offset
    rw [h.group,h.lane]
    exact congrArg (fun k : Fin S.launches.length => Team.raw k.val g i d u) h.launch
  rw [raw] at member
  exact ⟨_,_,_,_,step.event.trans (congrArg (Event.own _ _ _) (List.mem_singleton.mp member))⟩

private theorem BinRole.equal_rank (P : Timeline T F κ g u s N D)
    (a : BinRole T F κ g u s N e n) (b : BinRole T F κ g u s N f m)
    (same : n = m) (ne : e ≠ f) (write : H.X.Writes e) : H.X.AtomicWith e f := by
  cases a with
  | load _ _ _ quiet => exact (quiet write).elim
  | clear first =>
    cases b with
    | clear second => exact (ne (first.unique second (by omega))).elim
    | _ => omega
  | reset first =>
    cases b with
    | reset second => exact (ne (P.unique first second)).elim
    | _ => omega
  | @add t i d x ht hs _ _ r issue =>
    cases b with
    | @add v i' d' y hv slot _ _ r' issue' =>
      obtain rfl : i = i' := by omega
      obtain rfl : d = d' := by omega
      obtain ⟨left⟩ := issue r
      obtain ⟨right⟩ := issue' r'
      obtain ⟨_,_,_,_,le⟩ := ht.published left
      obtain ⟨_,_,_,_,ri⟩ := hv.published right
      exact (H.gpu_strong le ri (ht.launch.trans hv.launch.symm)).atomic
    | _ => omega

theorem Timeline.no_conflict (P : Timeline T F κ g u s N D)
    (ht : t.1 = κ) (hv : v.1 = κ) (gt : t.2.1.val/3 = g) (gv : v.2.1.val/3 = g)
    (he : H.X.ev e = .own t (t,n) j (.acc ⟨stateWord t (4*u+1024*s),op⟩))
    (hf : H.X.ev f = .own v (v,m) k (.acc ⟨stateWord v (4*u+1024*s),op'⟩))
    (ne : e ≠ f) (write : H.X.Writes e) :
    H.X.AtomicWith e f ∨ H.X.Cause e f ∨ H.X.Cause f e := by
  obtain ⟨p,a⟩ := P.classify ht gt he
  obtain ⟨q,b⟩ := P.classify hv gv hf
  rcases lt_trichotomy p q with lt|eq|gt
  · exact .inr (.inl ((a.rank P).before (b.rank P) H.ok lt))
  · exact .inl (a.equal_rank P b eq ne write)
  · exact .inr (.inr ((b.rank P).before (a.rank P) H.ok gt))

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Timeline.no_conflict
