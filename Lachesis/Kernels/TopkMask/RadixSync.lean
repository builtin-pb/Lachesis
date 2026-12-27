import Kernels.TopkMask.History
import Kernels.TopkMask.Counter

/-! # The counter's release and acquire patterns

All leaders marking and polling one counter are in the same launch.
A fence orders the preceding writes even when the mark is a reduction.
Only the returning atomic in the reset test heads an acquire pattern
with the later fence. A polling load acquires on its own. -/

namespace Lachesis.TopkMask.History
open Exec Front

variable {S : Launches} (H : History S) {a b x y : H.E}

private theorem launchAt_own {t r k u} (ha : H.X.ev a = .own t r k u) :
    H.X.launchAt a = t.1.val := by
  rw [← H.launch t]
  unfold Exec.launchAt Exec.cluOf Exec.launchOf Exec.ctaOf
  rw [ha, show H.X.thOf a = some t by simp [Exec.thOf, ha]]

/-- The two counter accesses, the release fence and acquiring load, or
the two fences of the reset protocol. This also supplies atomicity of
the local and global histogram increments. -/
theorem gpu_strong {t t' : S.Thread} {r r' i j u v}
    (ha : H.X.ev a = .own t r i u) (hb : H.X.ev b = .own t' r' j v) (same : t.1 = t'.1)
    (sa : H.X.scope? a = some .gpu := by simp [Exec.scope?, Exec.acc?, Op.scope?, Op.mapR, *])
    (sb : H.X.scope? b = some .gpu := by simp [Exec.scope?, Exec.acc?, Op.scope?, Op.mapR, *])
    (mem : H.X.IsMemOp a → H.X.IsMemOp b → u.fp = v.fp := by
      first | exact fun _ _ => rfl | simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, *]) :
    H.X.MorallyStrong a b := by
  have dev : H.X.deviceOf a = H.X.deviceOf b := by
    unfold Exec.deviceOf
    rw [H.launchAt_own ha, H.launchAt_own hb, same]
  refine ⟨.inr ⟨by simp [ScopeIncludes, sa, dev], by simp [ScopeIncludes, sb, dev]⟩, ?_, ?_⟩
  · exact (proxy_thread ha (.inr (.inl (by simp [Exec.strong, sa])))).trans
      (proxy_thread hb (.inr (.inl (by simp [Exec.strong, sb])))).symm
  · intro ma mb
    have eq := mem ma mb
    exact ⟨fun l => by simp [Exec.In, Exec.fp, ha, hb, eq],
      .inl (by simp [Exec.address, ha, hb, eq])⟩

/-- K218–223, K420–425, K556–561 and K910–915. Reductions and returning atomics have the
same release side, independently of their result. -/
theorem release_add {t u q r i j fp ret v}
    (hx : H.X.ev x = .own t q i (.fence (.thread .acqRel .gpu)))
    (ha : H.X.ev a = .own u r j (.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .gpu)
      (.atom (.alu (.add 32)) [1] 4) ret v⟩)) (po : H.X.po x a) :
    H.X.RelPattern x a := by
  refine ⟨?_, .inr ⟨?_, .inl ⟨po, .inl ?_⟩⟩⟩
  · rw [Exec.rel, hx]; rfl
  · unfold Exec.strong Exec.scope? Exec.acc?
    rw [ha]
    rfl
  · simp [Exec.Writes, Exec.acc?, hx]

/-- K915–923. The read side of the returning increment can acquire
through a fence even when K921 stores the result in the meantime. -/
theorem add_acquire {t u q r i j fp v}
    (ha : H.X.ev a = .own t q i (.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .gpu)
      (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩))
    (hy : H.X.ev y = .own u r j (.fence exitFence)) (po : H.X.po a y) :
    H.X.AcqPattern a y := by
  refine ⟨heads_own ha rfl (by simp [Op.query]), ?_, .inr ⟨?_, po, .inl ?_⟩⟩
  · rw [Exec.acq, hy]; rfl
  · unfold Exec.strong Exec.scope? Exec.acc?
    rw [ha]
    rfl
  · simp [Exec.Reads, Exec.acc?, hy]

/-- K234, K435, K571. The same argument at each acquire poll. -/
theorem poll_acquire {t q i fp c v}
    (ha : H.X.ev a = .own t q i (.acc ⟨fp, .read (.strong .acquire .gpu) (.wait c) v⟩)) :
    H.X.AcqPattern a a := by
  refine ⟨heads_own ha rfl (by simp [Op.blocks]), ?_, .inl rfl⟩
  unfold Exec.acq Exec.acc?
  rw [ha]
  rfl


variable {A : Finset H.E} {fp word : List (Option Nat × Loc)}

/-- The release fence synchronizes with a successful poll even when
the load reads a later mark than the one we wish to publish. -/
theorem counter_poll_sync {t u w : S.Thread} {q q' i j k l p p' ra rb va vb vr c} {r : H.E}
    (C : Counter H.X word A) (ha : a ∈ A) (hb : b ∈ A)
    (order : a = b ∨ H.X.co a b) (src : H.X.ReadsFrom b r)
    (hx : H.X.ev x = .own t q i (.fence (.thread .acqRel .gpu)))
    (ea : H.X.ev a = .own t p j (.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .gpu)
      (.atom (.alu (.add 32)) [1] 4) ra va⟩)) (px : H.X.po x a)
    (eb : H.X.ev b = .own u p' k (.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .gpu)
      (.atom (.alu (.add 32)) [1] 4) rb vb⟩))
    (er : H.X.ev r = .own w q' l (.acc ⟨fp, .read (.strong .acquire .gpu) (.wait c) vr⟩))
    (same : t.1 = w.1) (same' : u.1 = w.1) :
    H.X.Sync x r := by
  have le : H.X.rank A a ≤ H.X.rank A b := order.elim
    (fun e => le_of_eq (congrArg _ e)) (fun co => ((C.co_iff H.ok ha hb).mp co).le)
  exact C.poll_sync H.ok ha hb le src (H.gpu_strong eb er same').atomic
    (H.gpu_strong ea er same) (H.release_add hx ea px) (H.poll_acquire er)
    (H.gpu_strong hx er same) (by rintro rfl; rw [hx] at er; cases er)

/-- The release marking a completed row synchronizes with the fence
after the last leader's returning increment. -/
theorem counter_exit_sync {t u : S.Thread} {q q' i j k l p p' ra va vb}
    (C : Counter H.X word A) (ha : a ∈ A) (hb : b ∈ A) (co : H.X.co a b)
    (hx : H.X.ev x = .own t q i (.fence (.thread .acqRel .gpu)))
    (ea : H.X.ev a = .own t p j (.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .gpu)
      (.atom (.alu (.add 32)) [1] 4) ra va⟩)) (px : H.X.po x a)
    (eb : H.X.ev b = .own u p' k (.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .gpu)
      (.atom (.alu (.add 32)) [1] 4) (some .ret) vb⟩))
    (hy : H.X.ev y = .own u q' l (.fence exitFence)) (py : H.X.po b y)
    (same : t.1 = u.1) :
    H.X.Sync x y :=
  C.exit_sync H.ok ha hb ((C.co_iff H.ok ha hb).mp co) (H.gpu_strong ea eb same)
    (H.release_add hx ea px) (H.add_acquire eb hy py) (H.gpu_strong hx hy same)
    (by
      -- A single fence would put the two increments in reverse program order.
      rintro rfl
      apply H.ok.cohCause a b (.inr (.inl co))
      exact H.ok.base_cause (CausalPo.ordinary (H.graph.po_trans py px)
        (by simp [tcgen05, eb]) (by simp [tcgen05, ea])).base
        (by simp [proxy, eb]) (by simp [proxy, ea]) (by simp [address, Ev.fp, eb, ea]))

end Lachesis.TopkMask.History

#print axioms Lachesis.TopkMask.History.counter_poll_sync
#print axioms Lachesis.TopkMask.History.counter_exit_sync
