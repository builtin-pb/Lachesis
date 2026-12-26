import Proofs.Exist.Frontier
import Proofs.Exist.TailTimeline

/-!
# From offered operands to a scheduled rendezvous

First choose each lane's issued work at the current memory. It uses
only Tensor Memory, leaving the fresh meeting word intact. A failing
instance gives each active participant a whole record that says its line failed.
For a passing instance, perform all arrivals before testing the count.
-/

namespace Lachesis.Exist

variable {Th Cta Clu L R : Type} [DecidableEq L] [DecidableEq R] {P : Prog Th Cta Clu L R}

omit [DecidableEq L] [DecidableEq R] in
theorem Lane.Lead.mono {env : Env R L} {k : Nat}
    {A B : List (List (Ev L)) → Prop} (h : Lane.Lead P env k A)
    (f : ∀ ys, A ys → B ys) : Lane.Lead P env k B := by
  cases h with
  | take ha he data choose =>
    refine .take ha he data fun b hb => ?_
    obtain ⟨cs,cell,h⟩ := choose b hb
    exact ⟨cs,cell,fun v u w fits => f _ (h v u w fits)⟩
  | told hp ho data choose =>
    exact .told hp ho data fun b => f _ (choose b)

omit [DecidableEq R] in
theorem Lane.Tail.mono {env : Env R L} {s : TState R} {j : Lane.Duty}
    {A B : List (List (Ev L)) → Prop} (h : Lane.Tail P env s A j)
    (f : ∀ ys, A ys → B ys) : Lane.Tail P env s B j := by
  cases j with
  | immediate =>
    intro M
    obtain ⟨ys,hp,rest⟩ := h M
    exact ⟨ys,f _ hp,rest⟩
  | cta => exact fun u v => f _ (h u v)
  | cluster => exact fun v => f _ (h v)
  | grant =>
    simp only [Lane.Tail] at h ⊢
    split at h
    · rename_i he
      rw [ite_eq_left he]
      exact ⟨h.1,h.2.mono fun _ make w z => f _ (make w z)⟩
    · rename_i he
      rw [ite_eq_right he]
      exact fun w => f _ (h w)

variable [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [Inhabited Cta] [Inhabited Clu] [Fintype Th]
  [Inhabited L] {a : Cut P}

theorem Cut.slot_not_cell (a : Cut P) (t : Th) : ¬Cell P (a.slot t) :=
  fun h => (a.fit.meeting t _ _).1 (.inl h)

theorem Cut.slot_not_alloc (a : Cut P) (t : Th) {l} (hl : Allocator P l) : l ≠ a.slot t :=
  fun eq => (a.fit.meeting t _ _).1 (.inr (eq ▸ hl))

namespace Frontier

variable (F : Frontier a) {t : Th}

theorem After.shift {F : Frontier a} {pre : List (List (Effect L))} {ys zs : List (List (Ev L))}
    (h : F.After t pre (ys ++ zs)) : F.After t (pre ++ Lane.rows ys) zs := by
  obtain ⟨r,z,hp,he,hd,hr⟩ := h
  refine ⟨r,z,hp,?_,?_,hr⟩
  · rw [he,Lane.rows,Lane.rows,Lane.rows,List.map_append,List.append_assoc]
  · obtain ⟨xs,len,ho⟩ := hd
    exact ⟨xs ++ ys,by simp [len,Lane.rows],by rw [ho,List.append_assoc]⟩

/-- An argument or site disagreement is visible in every active
participant's check. The issue prefix and the meeting alone can run. -/
theorem failed (geo : Basis P) (hc : Counts P)
    (ht : t ∈ F.crew) (bad : ¬F.Good t) : Grows a ∨ Faults a := by
  have no (u) (hu : u ∈ F.lanes t) : ¬F.Good u :=
    fun yes => bad (F.uniform hc (F.mem.mp hu).1 ht (F.slot _ _ hu) yes).1
  let Q := fun (_ : Nat) (N : Mem L) => ∀ l, ¬Cell P l → N l = a.memory l
  have step (u) (hu : u ∈ F.lanes t) (k : Nat) (N : Mem L) (hn : Q k N) :
      ∃ ys, F.Served u ys ∧ Scan P.space N ys.flatten ∧ Q (k+1) (ys.flatten.foldl Effect.advance N) := by
    obtain ⟨pre,scan,keep,h⟩ := F.ready u (F.mem.mp hu).1 (F.instanceAt u) N
    have hn' := no u hu
    unfold Good Lane.Good at hn'
    rw [ite_eq_right hn'] at h
    obtain ⟨r,z,made,fault⟩ := h
    refine ⟨pre ++ [[],[]],⟨r,z,F.posted (F.mem.mp hu).1 made,made.stages_eq.symm,.inl fault⟩,?_⟩
    rw [List.flatten_append,show ([[],[]] : List (List (Effect L))).flatten = [] by rfl,List.append_nil]
    exact ⟨scan,fun l hl => (keep l hl).trans (hn l hl)⟩
  obtain ⟨xs,scan,keep,done,out⟩ := Lane.visit (F.nodup t) (Q := Q)
    (fun _ _ => rfl) (P := F.Served) step
  refine F.finish geo hc (us := F.lanes t) (List.ne_nil_of_mem (F.self ht))
    (fun _ hu => (F.mem.mp hu).1) ?_ (fun u hu yes => (no u hu yes).elim) xs scan ?_ done out
  · intro u hu v hv eq
    exact F.mem.mpr ⟨hv,eq.symm.trans (F.slot _ _ hu)⟩
  · intro c b
    rw [keep _ (fun h => (a.fit.bar c b).1 (.inl h))]
    exact a.credit c b

/-- The contents of each record after selecting its issue stages. -/
private def Response (t : Th) (pre : List (List (Effect L))) (ord : Bool) :=
  ∀ v w, Lane.Tail P (P.env t) (a.s t)
    (fun ys => F.After t pre (syncEvs (P.env t) (a.s t) (a.mask t) (F.arg t) ord
      (Lane.answer (F.instanceAt t) v w) ++ ys)) (F.duty t)

private theorem before (good : ∀ u ∈ F.crew, F.Good u)
    (t : Th) {M : Mem L} :
    ∃ (xs : Timeline Th L) (ord : Th → Bool),
      let N := (Timeline.events xs).foldl Effect.advance M
      Scan P.space M (Timeline.events xs) ∧ (∀ l, ¬Cell P l → N l = M l) ∧
        (∀ u ∈ F.lanes t, F.Response u (Timeline.column xs u) (ord u)) ∧
        (∀ u ∉ F.lanes t, Timeline.column xs u = []) := by
  let Q := fun (_ : Nat) (N : Mem L) => ∀ l, ¬Cell P l → N l = M l
  have step (u) (hu : u ∈ F.lanes t) (k : Nat) (N : Mem L) (hn : Q k N) :
      ∃ ys, (∃ ord, F.Response u ys ord) ∧ Scan P.space N ys.flatten ∧ Q (k+1) (ys.flatten.foldl Effect.advance N) := by
    have hmem := (F.mem.mp hu).1
    obtain ⟨pre,scan,keep,h⟩ := F.ready u hmem (F.instanceAt u) N
    have yes := good u hmem
    unfold Good Lane.Good at yes
    rw [ite_eq_left yes] at h
    obtain ⟨ord,make⟩ := h
    refine ⟨pre,⟨ord,?_⟩,scan,fun l hl => (keep l hl).trans (hn l hl)⟩
    intro v w
    apply (make v w).mono
    rintro ys ⟨r,z,made,hz⟩
    exact ⟨r,z,F.posted hmem made,made.stages_eq,made.own_eq,hz.imp_right (fun hz => ⟨yes,hz⟩)⟩
  obtain ⟨xs,scan,keep,ready,out⟩ := Lane.visit (F.nodup t) (Q := Q)
    (fun _ _ => rfl) (P := fun u ys => ∃ ord, F.Response u ys ord) step
  choose! ord ho using ready
  exact ⟨xs,ord,scan,keep,ho,out⟩

theorem reach (good : ∀ u ∈ F.crew, F.Good u) (t : Th)
    {M : Mem L} (fresh : (M (a.slot t)).2 = .arrived 0) :
    ∃ xs : Timeline Th L,
      let N := (Timeline.events xs).foldl Effect.advance M
      Scan P.space M (Timeline.events xs) ∧ (∀ l, l ≠ a.slot t → ¬Cell P l → N l = M l) ∧
      (∀ u ∈ F.lanes t,
        (F.Full t → (N (a.slot u)).2 = .arrived ((P.env u).peers (a.mask u)) ∧
          Lane.Tail P (P.env u) (a.s u) (F.After u (Timeline.column xs u)) (F.duty u)) ∧
        (¬F.Full t → ∃ r z, Posted a F.offers u r z ∧ Timeline.column xs u <+: stages r ∧
          ∀ Z : Mem L, Retains P {a.slot t} N Z → Stalled P.space Z r (Timeline.column xs u).length)) ∧
      (∀ u ∉ F.lanes t, Timeline.column xs u = []) := by
  obtain ⟨pre,ord,hpre,keep,ready,out⟩ := F.before good t (M := M)
  have hp (u) (hu : u ∈ F.lanes t) := peers_same (F.slot t u hu)
  obtain ⟨xs,hs,keep',he,make,out'⟩ := Lane.sync_batch (M := (Timeline.events pre).foldl Effect.advance M) (F.nodup t) (F.slot t) hp
    (F.size t) (by rw [keep _ (a.slot_not_cell _),fresh]) F.arg F.instanceAt ord
  refine ⟨pre ++ xs,?_⟩
  dsimp only
  rw [Timeline.events_append,List.foldl_append]
  refine ⟨hpre.append hs,fun l hl hn => (keep' l hl).trans (keep l hn),?_,?_⟩
  · intro u hu
    obtain ⟨v,w,hf,hp'⟩ := make u hu
    have tail := ready u hu v w
    rw [Timeline.column_append]
    constructor
    · intro full
      refine ⟨?_,?_⟩
      · rw [F.slot _ _ hu,he,hp _ hu,show (P.env t).peers (a.mask t) = _ from full]
      · rw [hf full.symm]
        exact tail.mono (fun _ h => h.shift)
    · intro short
      have lt := lt_of_le_of_ne (F.size t) (Ne.symm short)
      obtain ⟨col,st⟩ := hp' lt
      obtain ⟨ys,after⟩ := tail.some
      rw [col]
      exact after.park (k := 1) (fun Z hl => (st Z (hl.keep _ (.inl rfl))).append ys)
  · intro u hu
    rw [Timeline.column_append,out u hu,out' u hu,List.nil_append]

theorem sync (good : ∀ u ∈ F.crew, F.Good u) (ht : t ∈ F.crew) (full : F.Full t)
    (M : Mem L) (fresh : (M (a.slot t)).2 = .arrived 0) : F.Synced (F.lanes t) M := by
  obtain ⟨xs,scan,keep,cols,out⟩ := F.reach good t (M := M) fresh
  exact ⟨xs,scan,fun l hn hl => keep l (hl t (F.self ht)) hn,
    fun u hu => (cols u hu).1 full,out⟩

theorem incomplete (good : ∀ u ∈ F.crew, F.Good u) (ht : t ∈ F.crew) (short : ¬F.Full t) :
    Parked a F.offers {u | u ∈ F.lanes t} {a.slot t} := by
  constructor
  · rintro l (rfl : l = a.slot t)
    exact a.fit.meeting t _ _
  · intro M same
    have he : (M (a.slot t)).2 = .arrived 0 := by rw [same.keep _ (.inl rfl),a.fresh_value (F.present _ ht).named]
    obtain ⟨xs,scan,keep,cols,out⟩ := F.reach good t (M := M) he
    refine ⟨xs,scan,Consumes.same (fun l hl => keep l (a.slot_not_alloc t hl) (by simp [Cell,a.fit.alloc hl])),?_,
      fun u hu => (cols u hu).2 short,out⟩
    exact fun l hl hn => keep l hl (fun h => hn (.inl h))

/-- Synchronize whole warps in sequence. One warp may overwrite Tensor
Memory before the next issues its work. Other slots retain their counts,
and no CTA word changes until the tails are served. -/
theorem joined (good : ∀ u ∈ F.crew, F.Good u) {qs : List Th}
    (nd : (qs.map a.slot).Nodup) (all : ∀ u ∈ qs, u ∈ F.crew ∧ F.Full u)
    (M : Mem L) (fresh : ∀ u ∈ qs, (M (a.slot u)).2 = .arrived 0) :
    F.Synced (qs.flatMap F.lanes) M := by
  induction qs generalizing M with
  | nil =>
    exact ⟨[],trivial,fun _ _ _ => rfl,by simp,fun _ _ => rfl⟩
  | cons t qs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨⟨ht,full⟩,rest⟩ := List.forall_mem_cons.mp all
    obtain ⟨xs,scan,keep,on,off⟩ := F.sync good ht full M (fresh t List.mem_cons_self)
    have sep (u) (hu : u ∈ F.lanes t) (v) (hv : v ∈ qs.flatMap F.lanes) : a.slot u ≠ a.slot v := by
      obtain ⟨q,hq,hv⟩ := List.mem_flatMap.mp hv
      intro eq
      exact nd.1 (List.mem_map.mpr ⟨q,hq,(F.slot _ _ hv).symm.trans (eq.symm.trans (F.slot _ _ hu))⟩)
    have free (q) (hq : q ∈ qs) : ((Timeline.events xs).foldl Effect.advance M (a.slot q)).2 =
        .arrived 0 := by
      rw [keep _ (a.slot_not_cell _)]
      · exact fresh q (List.mem_cons_of_mem _ hq)
      · exact fun u hu => Ne.symm (sep u hu q (List.mem_flatMap.mpr ⟨q,hq,F.self (rest q hq).1⟩))
    obtain ⟨ys,scan',keep',on',off'⟩ := ih nd.2 rest _ free
    rw [List.flatMap_cons]
    refine ⟨xs ++ ys,?_⟩
    rw [Timeline.events_append,List.foldl_append]
    refine ⟨scan.append scan',?_,?_,?_⟩
    · intro l hn hl
      rw [keep' _ hn (fun u hu => hl _ (List.mem_append_right _ hu))]
      exact keep _ hn fun u hu => hl _ (List.mem_append_left _ hu)
    · intro u hu
      rw [Timeline.column_append]
      rcases List.mem_append.mp hu with h | h
      · rw [off' u (fun h' => sep u h u h' rfl),List.append_nil,
          keep' _ (a.slot_not_cell _) (sep u h)]
        exact on u h
      · rw [off u (fun h' => sep u h' u h rfl),List.nil_append]
        exact on' u h
    · intro u hu
      rw [Timeline.column_append,off u (fun h => hu (List.mem_append_left _ h)),
        off' u (fun h => hu (List.mem_append_right _ h)),List.nil_append]

end Frontier

end Lachesis.Exist
