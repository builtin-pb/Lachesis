import Kernels.GatedDelta.ExistsOne
import Proofs.Exist.Ended

/-! # Serial execution of a stream with tensor maps in memory

Use GatedDelta's prefix, which carries the checked layout of the copy it actually
replayed. The staging argument from Proofs.Exist.Staged still applies. A
gate cannot introduce a copy, its held threads contribute no unit, and
replay of one line is supplied for the stage that executed it. -/

namespace Lachesis.GatedDelta.Serial

open Exist Exec List Lachesis.Real
open Front (Reg)
open Realizable (Answers byRank closed run_valid)

variable {Th Cta Clu L : Type} {host : HostProgram Clu L} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]

set_option maxHeartbeats 4000000 in
reuse_serial Hosted.fit, Hosted.order, Hosted.first, Hosted.maps, initial, Staged.wave, Staged.steps,
  Staged.intact, gather_eq, Invariant.finish

/-- A cut of a stage, in a later one. -/
noncomputable def regate {Q : Prog Th Cta Clu L Reg} {A B : Set Th} (a : Cut (gate Q A)) (le : A ⊆ B) (fit : Basis (gate Q B)) (next : ∀ t, PlacedAt ((gate Q B).env t) (a.s t)) :
    Cut (gate Q B) where
  fit := fit
  rs := a.rs
  s := a.s
  run t := by
    by_cases ht : t ∈ B
    · rw [gate_env ht]; exact (gate_run (a.run t)).1
    · have hA : t ∉ A := fun h => ht (le h)
      have same : (gate Q B).env t = (gate Q A).env t := by simp [gate,ht,hA]
      rw [same]; exact a.run t
  met := a.met
  failed := a.failed
  called := a.called
  key := a.key
  mono := a.mono
  placed t r hr := a.placed t r hr
  ok := a.ok
  intact := a.intact
  next := next
  clocks := a.clocks
  fresh := a.fresh
  memory := a.memory
  snapshot := a.snapshot
  credit := a.credit

theorem gate_placed {Q : Prog Th Cta Clu L Reg} {A : Set Th} {t : Th} {s : TState Reg}
    (h : PlacedAt (Q.env t) s) : PlacedAt ((gate Q A).env t) s :=
  ⟨fun g a b line => h.1 g a b (gate_line line).1,
    fun _ _ _ _ _ _ _ _ _ line => h.2 _ _ _ _ _ _ _ _ _ (gate_line line).1⟩

variable {P : Prog Th Cta Clu L Reg host} {A : Set Th}

theorem Staged.placed (H : Hosted P) {p : Prefix (gate P.flat A)} (st : Staged P A p)
    (ok : Answers p.full) (t : Th) : PlacedAt (P.flat.env t) (p.s t) := by
  obtain ⟨rs,_,run,runs,G,hx,_,adm⟩ := st.sound H ok
  exact H.maps rs runs hx adm t _ (run t)

open Classical in
/-- **The held threads at their first event**, beside a stop of the stage: a wave of the whole program that gives each of
them the record of its launch's start, and performs none of it. -/
theorem held_back (H : Hosted P)
    {a : Cut (gate P.flat A)} (st : Staged P A a.toPrefix) (closed : Closed P A a.s) {w : Wave a}
    (run : ∀ t ∈ w.group, t ∈ A) (out : ∀ t ∉ w.group, Exited ((gate P.flat A).env t) (a.s t)) :
    ∃ v : Wave (regate a (Set.subset_univ A) (H.fit.gate fun _ _ _ _ => trivial) fun t => gate_placed (st.placed H a.ok t)),
      v.xs = w.xs ∧ (∀ t, t ∈ v.group ↔ t ∈ w.group ∨ t ∉ A) ∧ (∀ t ∈ A, v.recOf t = w.recOf t ∧ v.dest t = w.dest t) ∧
      ∀ t ∉ A, ∃ x, x ∈ (v.recOf t).own.flatten := by
  let Q := gate P.flat Set.univ
  let a' : Cut Q := regate a (Set.subset_univ A) (H.fit.gate fun _ _ _ _ => trivial) fun t => gate_placed (st.placed H a.ok t)
  have env (t) : Q.env t = P.flat.env t := gate_env (Set.mem_univ t)
  have slot {t} (ht : t ∈ A) : a'.slot t = a.slot t := by
    change slotAt (Q.env t) (a.s t) = slotAt _ (a.s t)
    rw [env,gate_env ht]
  have first {t} (ht : t ∉ A) : Valid (Q.env t) (a.s t) ⟨[[.asyncWait .start]],[]⟩ (a.s t).adv := by
    obtain ⟨u,hp,_⟩ := closed t ht
    have line : (Q.env t).code[(a.s t).pc]? = some (none,.asyncWait .start) := by
      rw [env,gate_end ht (a.run t) (out t fun h => ht (run t h))]; exact H.first u t hp
    unfold Valid
    rw [line]
    exact ⟨.all .leftover,.all 0,rfl⟩
  have offered {t o} (h : w.offers t = some o) : t ∈ A :=
    by_contra fun ht => by simp [w.off t fun hg => ht (run t hg)] at h
  have inner {t} (ht : t ∈ A) : a.gather w.offers (a.slot t) = a'.gather w.offers (a'.slot t) := by
    rw [slot ht]
    exact gather_eq fun q o => exists_congr fun u =>
      ⟨fun ⟨hs,hl,ho⟩ => ⟨(slot (offered ho)).trans hs,hl,ho⟩,fun ⟨hs,hl,ho⟩ => ⟨(slot (offered ho)).symm.trans hs,hl,ho⟩⟩
  refine ⟨{
    group := w.group ∪ Finset.univ.filter (· ∉ A)
    offers := w.offers
    recOf := fun t => if t ∈ A then w.recOf t else ⟨[[.asyncWait .start]],[]⟩
    dest := fun t => if t ∈ A then w.dest t else (a.s t).adv
    xs := w.xs
    on := fun t ht => ?_
    off := fun t ht => w.off t fun h => ht (Finset.mem_union_left _ h)
    frames := fun t ht => ?_
    quiet := fun t ht => w.quiet t fun h => ht (Finset.mem_union_left _ h) },rfl,fun t => by simp,
    fun t ht => ⟨ite_eq_left ht,ite_eq_left ht⟩,fun t ht => ⟨.asyncWait .start,by simp [ht]⟩⟩
  · by_cases hA : t ∈ A
    · have on_ := w.on t ((Finset.mem_union.mp ht).resolve_right (by simp [hA]))
      simp only [ite_eq_left hA]
      refine ⟨?_,fun o ho => ?_,fun l o y => ?_,on_.failed,on_.called⟩
      · change Valid (Q.env t) _ _ _
        rw [env,← gate_env hA]
        exact on_.valid
      · have := on_.named o ho
        change (lineMask (Q.env t) (a.s t)).testBit _
        rw [env,← gate_env (Q := P.flat) hA]
        exact this
      · rw [on_.meets]
        change _ ↔ a'.slot t = l ∧ w.offers t = some o ∧ y = a'.gather w.offers l
        rw [slot hA]
        refine and_congr_right fun eq => ?_
        rw [← eq,inner hA,slot hA]
    · simp only [ite_eq_right hA]
      have none' : w.offers t = none := by_contra fun h => hA (offered (Option.ne_none_iff_exists'.mp h).choose_spec)
      exact ⟨first hA,by simp [none'],by simp [none'],by simp [UnitFits],by simp⟩
  · by_cases hA : t ∈ A
    · have hw := (Finset.mem_union.mp ht).resolve_right (by simp [hA])
      simpa only [ite_eq_left hA] using w.frames t hw
    · rw [w.quiet t fun h => hA (run t h)]
      exact List.nil_prefix


set_option maxHeartbeats 4000000 in
reuse_serial Staged.hangs

/-- The stage induction with a replay proof for each stage. The only
new premise compared with Exist.Hosted.realizable is used by finish. -/
theorem Hosted.realizable (H : Hosted P) (keep : ∀ A, Invariant (Staged P A))
    (safe : P.Safe) : Realizable P := by
  classical
  obtain ⟨n,bound⟩ := safe.parts.2.1
  suffices go : ∀ m (A : Set Th), Aᶜ.ncard = m → (∀ t u, P.clu (P.cta t) = P.clu (P.cta u) → t ∈ A → u ∈ A) →
      ∀ a : Cut (gate P.flat A), Staged P A a.toPrefix → Realizable P from
    go _ ∅ rfl (fun _ _ _ h => h) (initial (H.fit.gate fun _ _ _ h => h) fun t => gate_placed (Staged.placed H (A := ∅)
      (p := nothing (H.fit.gate fun _ _ _ h => h)) (fun _ _ _ h => (Set.notMem_empty _ h).elim) (nothing_answers _) t)) fun _ _ _ h => h.elim
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A hm whole a st
    obtain ⟨b,sb,last⟩ := (keep A).finish (fun p h ok t => h.steps H safe.parts.1 ok t)
      (fun p h ok t => gate_placed (h.placed H ok t)) (fun p h ok => h.intact H safe ok)
      (fun p h ok t r hr => Bool.eq_false_iff.mp ((h.defined H safe.parts.1 ok).2 t r hr))
      (n := ∑ _ : Th, n) (fun p h ok => Finset.sum_le_sum fun t _ => by
        obtain ⟨rs,eq,_,runs,G,hx,_,adm⟩ := h.sound H ok
        rw [eq,flatten,List.length_map]
        exact (bound rs runs _ G hx adm).1 t) a st
    let B : Set Th := {u | ∀ t, Prereq P t u → t ∈ A ∧ Exited (P.env t) (b.s t)}
    have grown : A ⊆ B := fun u hu t hp => by
      obtain ⟨ht,ex,_⟩ := sb t u hp hu
      exact ⟨ht,(open_exited ht).mp ex⟩
    by_cases more : B ⊆ A
    · have closed : Closed P A b.s := fun u hu => by
        obtain ⟨t,h⟩ := not_forall.mp fun h : ∀ t, _ => hu (more h)
        exact ⟨t,Classical.not_imp.mp h⟩
      rcases last with out | ⟨w,_,stalls⟩
      · have all : ∀ k u, host.launch (P.clu (P.cta u)) = k → u ∈ A := by
          intro k
          induction k using Nat.strong_induction_on with
          | ind k ih =>
            rintro u rfl
            refine more fun t hp => ?_
            have ht := ih _ (H.order t u hp) t rfl
            exact ⟨ht,(open_exited ht).mp (out t)⟩
        obtain ⟨rs,_,run,runs,G,hx,_,adm⟩ := sb.sound H b.ok
        exact ⟨rs,fun t => ⟨_,run t,.inl ((open_exited (all _ t rfl)).mp (out t))⟩,runs.issued,_,G,hx,adm⟩
      · exact (safe.2 (sb.hangs H safe.parts.1 whole closed stalls)).elim
    · have part : ∀ t u, P.clu (P.cta t) = P.clu (P.cta u) → t ∈ B → u ∈ B := fun t u eq ht v hp =>
        ht v (by unfold Exist.Prereq at hp ⊢; rwa [eq])
      have fit := H.fit.gate (A := B) fun t u eq => part t u (congrArg P.clu eq)
      refine ih _ ?_ B rfl part (regate b grown fit fun t => gate_placed (sb.placed H b.ok t)) fun t u hp hu => ?_
      · rw [← hm]
        exact Set.ncard_lt_ncard (compl_lt_compl_iff_lt.mpr ⟨grown,more⟩) (Set.toFinite _)
      · obtain ⟨ht,ex⟩ := hu t hp
        refine ⟨grown ht,by rw [gate_env (grown ht)]; exact ex,(sb.defined H safe.parts.1 b.ok).2 t,?_⟩
        by_cases hA : u ∈ A
        · exact (sb t u hp hA).2.2.2
        · exact fun x y _ hy _ yu => (hA (gate_quiet (p := b.toPrefix) ⟨y,hy⟩ yu)).elim

end Lachesis.GatedDelta.Serial
