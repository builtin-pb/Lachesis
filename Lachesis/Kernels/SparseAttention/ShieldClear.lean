import Kernels.SparseAttention.ShieldMatrix
import Kernels.SparseAttention.ShieldTiles

/-! # All the accesses outside the scheduler protocol -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}

private theorem word (h : Setup k d) {w : Win} (hw : w = .sp .shared ∨ w = .cluster)
    {al n A : Nat} {ls : List Loc} (ho : off n A = true)
    (hl : (env k d t).bytes w al n A = some ls) :
    ∀ l ∈ ls, ∀ b, Mild l b ∧ MildU l b := fun l hm b => by
  obtain ⟨j, hj, hl⟩ := bytes_at hl l hm
  exact off_at h hw ho hj hl b

private theorem async_clear (h : Setup k d) {dst src n : Src Reg} {A w : Nat}
    {told : Told} {pick : Pick} (ha : s.val (env k d t) dst = some A) (ho : off w A = true)
    (hs : Instr.step (env k d t) s told pick (.cpAsync dst src w n) = some (r,z)) : Clear r := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hs
  obtain ⟨_, -, _, -, _, he, ld, hld, _, -, hs⟩ := hs
  rw [ha] at he
  cases he
  have hd := word h (.inl rfl) ho hld
  split at hs
  all_goals
    simp only [Option.bind_eq_some_iff,
      Option.some.injEq, Prod.mk.injEq, exists_eq_left'] at hs
    first | obtain ⟨rfl, -⟩ := hs | obtain ⟨ls, hls, rfl, -⟩ := hs
    refine ⟨by simp, fun us hus b hb l hl => ?_⟩
    simp only [List.mem_singleton] at hus; subst hus
    rcases List.mem_append.1 hb with hb | hb
    · first
      | (simp at hb; done)
      | (simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
         rcases hb with rfl | rfl
         · obtain ⟨_,_,he⟩ := bytes_at hls l hl
           exact (heap_else h he).mildU
         · exact (hd l (List.mem_of_mem_take hl) _).2)
    · split at hb
      · simp at hb; subst hb; exact (hd l (List.mem_of_mem_drop hl) _).2
      · simp at hb

set_option maxHeartbeats 2000000 in
theorem clear_step (h : Setup k d) {p : Nat} (ha : Addressed p (env k d t) s)
    {i : Instr Reg} (hc : clearAt p i = true) {told : Told} {pick : Pick}
    (hs : Instr.step (env k d t) s told pick i = some (r,z)) : Clear r := by
  unfold clearAt at hc
  split at hc
  · obtain ⟨y,vd,h2⟩ := ha hc
    rw [nbeq] at h2; subst y
    have hm : (env k d t).tmap (place 896) = some (Box.entry k 2).2 := Box.lookup h t 2
    obtain ⟨_,_,_,_,_,_,_,hls,hld,rfl,_⟩ :=
      step_cpTileStore (by rw [TState.num_of_val vd, hm]; rfl) hs
    refine ⟨by simp [storeRec], fun us hu a ha l hl => ?_⟩
    obtain rfl := List.mem_singleton.1 hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · obtain ⟨n, -, hl⟩ := mapM_mem hls l hl
      obtain ⟨c, p, rfl⟩ := shared_byte h (.inl rfl) hl
      exact ⟨fun _ _ => by rw [sm_eq]; nofun, fun hw => by cases hw⟩
    · obtain ⟨_, _, hl⟩ := mapM_mem hld l hl
      exact (heap_else h hl).mildU
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq] at hc
    obtain ⟨⟨⟨⟨hw,hn⟩,h1⟩,h2⟩,h3⟩ := hc
    obtain ⟨_,vs,hy⟩ := ha h1
    obtain ⟨_,vd,hd⟩ := ha h2
    obtain ⟨_,vb,hb⟩ := ha h3
    simp only [Bool.and_eq_true,Nat.ble_eq] at hd
    exact tile_safe h hw hn vd vs vb hd hy hb hs
  · obtain ⟨A, va, h1⟩ := ha hc
    simp only [Instr.step, va, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨ls, hl, _, -, _, -, _, -, rfl, -⟩ := hs
    refine ⟨fun st hst a ha l hm => ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hst
    simp only [List.mem_singleton, Ev.acc.injEq] at ha; subst ha
    exact (word h (.inl rfl) h1 hl l hm _).1
  · obtain ⟨A, va, h1⟩ := ha hc
    simp only [Instr.step, va, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨ls, hl, _, -, _, -, _, -, _, -, rfl, -⟩ := hs
    refine ⟨fun st hst a ha l hm => ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;>
      (simp only [List.mem_singleton, Ev.acc.injEq] at ha; subst ha
       exact (word h (.inl rfl) h1 hl l hm _).1)
  · obtain ⟨A, va, h1⟩ := ha hc
    simp only [Instr.step, va, Option.bind_eq_bind, Option.bind_some, Option.mapM_none,
      Option.pure_def, Env.dests_none, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons,
      List.mapM_nil, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, us, ⟨u, ⟨ls, hl, rfl⟩, rfl⟩, rfl, -⟩ := hs
    refine ⟨by simp, fun us hu a ha l hm => ?_⟩
    obtain rfl := List.mem_singleton.1 hu
    obtain rfl := List.mem_singleton.1 ha
    exact (word h (.inr rfl) h1 hl l hm _).2
  · obtain ⟨A, va, h1⟩ := ha hc
    simp only [Instr.step, va, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨ls, hl, rfl, -⟩ := hs
    refine ⟨by simp, fun us hu a ha l hm => ?_⟩
    obtain rfl := List.mem_singleton.1 hu
    obtain rfl := List.mem_singleton.1 ha
    exact (word h (.inl rfl) h1 hl l hm _).2
  · obtain ⟨A, va, h1⟩ := ha hc
    simp only [Instr.step, va, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨ls, hl, _, -, rfl, -⟩ := hs
    refine ⟨fun st hst a ha l hm => ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hst
    simp only [List.mem_singleton, Ev.acc.injEq] at ha; subst ha
    exact (word h (.inr rfl) h1 hl l hm _).1
  · obtain ⟨_,hd,ho⟩ := ha hc
    exact async_clear h hd ho hs
  · obtain ⟨A, va, h1⟩ := ha hc
    simp only [Instr.step, loadStep, va, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨ls, hl, rfl, -⟩ := hs
    refine ⟨fun st hst a ha l hm => ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hst
    obtain ⟨⟨fp, j⟩, hf, ha⟩ := List.mem_map.1 ha
    cases ha
    obtain ⟨j, hj, hl⟩ := elems_at hl fp (List.fst_mem_of_mem_zipIdx hf) l hm
    exact (off_at h (.inl rfl) h1 hj hl _).1
  · obtain ⟨A, va, h1⟩ := ha hc
    simp only [Instr.step, va, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨ls, hl, _, -, rfl, -⟩ := hs
    refine ⟨fun st hst a ha l hm => ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hst
    obtain ⟨⟨fp, j⟩, hf, ha⟩ := List.mem_map.1 ha
    cases ha
    obtain ⟨j, hj, hl⟩ := elems_at hl fp (List.of_mem_zip hf).1 l hm
    exact (off_at h (.inl rfl) h1 hj hl _).1
  · obtain ⟨_,vb,h1⟩ := ha hc
    simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true',← Bool.not_eq_true,nbeq] at h1
    exact bar_clear h1.1 h1.2 vb hs
  · exact mma_clear h hs
  · exact tcp_clear h hs
  · exact easy_clear h hc hs

end Lachesis.SparseAttention.Shield
