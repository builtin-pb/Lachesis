import Proofs.Snapshot.Fp8Gemm.Cells.Gates
import Proofs.Snapshot.Fp8Gemm.Defined.Transfers
import Proofs.Snapshot.Fp8Gemm.Output.Orders

/-! # No two visits have the same half tile

A thread's first visit works on its own cluster's tile, a later one on that of the cluster the reply before it named. All
threads of a cluster read the same replies. The host's scheduler starts no thread of a cancelled cluster and cancels each
cluster once, so the cluster determines the visit up to the CTA, and the place in the cluster determines the CTA. A thread's
visit is the number of loops it has finished, which with the line tells how often it has used barrier 1. -/
namespace Lachesis.Gemm.Output
open Front Project Flow Reader Scheduler Named
open Defined.Tile (mine site)

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G}
  {t t' : Thread ℓ} {d d' : Client} {i i' k k' : Nat} {u : Fin ℓ.nctas}

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
/-- A visit is crossed in order. -/
theorem in_order : forwards program.body 1130 1852 = true := by by_reduction

/-- How visit `i` of thread `t` came by cluster `C`: it is the CTA's own, or the reply of the visit before names it. -/
inductive Works (v : View h runs G) (t : Thread ℓ) (C : Nat) : Nat → Prop
  | own : C = ℓ.clusters.clu t.1 → Works v t C 0
  | given {n : Nat} : n < (v.book t).last → clcAnswer ℓ.clusters ((v.book t).raw n) = some (some C) → Works v t C (n+1)

theorem unmarked {hit : Nat → Bool} {k : Nat} (no : ∀ m < k, hit m = false) : tally hit k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tally,ih fun m hm => no m (by omega),no k (by omega)]; rfl

theorem laps_from (le : k < i) (none' : ∀ m, k < m → m < i → ((v.run t).st m).pc ≠ 1852) :
    laps v t i = laps v t k + (((v.run t).st k).pc == 1852).toNat := by
  induction i,le using Nat.le_induction with
  | base => rfl
  | succ i le ih =>
    rw [laps,tally,← laps,ih fun m lo hi => none' m lo (by omega)]
    simp [none' i (by omega) (by omega)]

/-- The visit is the number of finished loops. -/
theorem visit_laps (role : View.assigned t .output) (at_ : v.Within t i k) (live : k ≤ (runs t).length) : laps v t k = i := by
  have entry := (v.lower t i).trans (at_.lo.trans live)
  have first : laps v t (v.head t 0) = 0 := by
    obtain ⟨_,s,_⟩ := v.turns t role entry
    have low : v.head t 0 ≤ (runs t).length := ((v.grows t).monotone (Nat.zero_le i)).trans (at_.lo.trans live)
    have start := s.entry
    have enter := (v.header t role (Nat.zero_le _) low).1
    refine unmarked fun m hm => ?_
    by_contra! bad
    have pc : ((v.run t).st m).pc = 1852 := by simpa using bad
    have lt : v.entry t < v.head t 0 := by
      refine lt_of_le_of_ne s.setup.le fun eq => ?_
      rw [← eq,start] at enter; exact absurd enter (by decide)
    have := (v.run t).past_head Defined.Output.header (k := m) (j := v.head t 0 - 1) (by rw [pc]; decide) (by omega) (by omega)
    have := (s.setup.inside (k := v.head t 0 - 1) (by omega) (by omega) (by omega)).2
    change _ < 1130 at this
    omega
  have go : ∀ m ≤ i, laps v t (v.head t m) = m := by
    intro m hm
    induction m with
    | zero => exact first
    | succ m ih =>
      obtain ⟨q,eq,atQ,lo,before⟩ := v.boundary t role (by have := at_.bound; omega : m ≤ _) entry
      have top := ((v.grows t).monotone hm).trans (at_.lo.trans live)
      rw [eq,laps,tally,← laps,show (((v.run t).st q).pc == 1852) = true by simp [atQ (by omega)]; rfl,Bool.toNat_true]
      congr 1
      rcases lo.eq_or_lt with e|lt
      · rw [← e]; exact ih (by omega)
      rw [laps_from lt fun r hr hq => (before r hr.le hq (by omega)).ne]
      rw [ih (by omega),show (((v.run t).st (v.head t m)).pc == 1852) = false by
        have : _ < 1852 := before _ le_rfl lt (by omega); simpa using this.ne]
      rfl
  obtain ⟨q,eq,_,_,before⟩ := v.boundary t role at_.bound entry
  have hi := at_.hi
  rcases at_.lo.eq_or_lt with e|lt
  · rw [← e]; exact go i le_rfl
  rw [laps_from lt fun r hr hq => (before r hr.le (by omega) (by omega)).ne,go i le_rfl,
    show (((v.run t).st (v.head t i)).pc == 1852) = false by have : _ < 1852 := before _ le_rfl (by omega) (by omega); simpa using this.ne]
  rfl

variable (w : Whole v)
include w

/-- An epilogue record is in some visit. -/
theorem Whole.visit {r : StepOut Loc} (row : (runs t)[k]? = some r) (ne : r ≠ ⟨[],[]⟩) (lo : 1130 ≤ ((v.run t).st k).pc)
    (hi : ((v.run t).st k).pc ≤ 1852) : 4 ≤ t.2.val/32 ∧ ∃ i, v.Within t i k := by
  obtain ⟨_,s⟩ := (v.log t).chose
  have four := role (v := v) row ne rfl (by omega) (by omega)
  exact ⟨four,v.within (Cells.epilogue h four) (s.range (by omega) (by omega) row ne).1 (List.getElem?_eq_some_iff.mp row).1.le lo hi⟩

/-- An epilogue line is met once in a visit. -/
theorem Whole.same_record (four : 4 ≤ t.2.val/32) (x : v.Within t i k) (y : v.Within t i k') (lt : k < (runs t).length)
    (lt' : k' < (runs t).length) (pc : ((v.run t).st k).pc = ((v.run t).st k').pc) : k = k' := by
  have never {k k' : Nat} (x : v.Within t i k) (y : v.Within t i k') (live : k' < (runs t).length)
      (pc : ((v.run t).st k).pc = ((v.run t).st k').pc) : ¬k < k' := fun lt => by
    have role := Cells.epilogue h four
    have low := x.lo.trans (lt.trans live).le
    obtain ⟨q,eq,_,_,before⟩ := v.boundary t role x.bound ((v.lower t i).trans low)
    refine absurd pc ((v.run t).forward (w.real t) (m := k) in_order (fun m lo hi => ⟨?_,before m (x.lo.trans lo) (by have := y.hi; omega) (by omega)⟩)
      live le_rfl lt).ne
    exact (v.run t).past_head Defined.Output.header (k := v.head t i) (by rw [(v.header t role x.bound low).1]; decide) (x.lo.trans lo) (by omega)
  have a := never x y lt' pc
  have b := never y x lt pc.symm
  omega

/-- A thread past its turn `i` holds what the cluster's request `i` got. -/
theorem Whole.replied (here : InCluster ℓ u t) (role : View.assigned t d) (le : i ≤ (v.book t).last) (past : v.head t (i+1) ≤ (runs t).length) :
    CLC.answered v u i ((v.book t).raw i) := by
  obtain ⟨x,rfl⟩ := place_covers h here
  have hx : x ∈ readers := reader_iff.mpr (by
    unfold View.assigned at role
    rw [place_job] at role
    rw [role]; nofun)
  have before := (v.answer_span _ role le ((v.lower _ _).trans past)).2
  obtain ⟨_,ack⟩ := CLC.acknowledged v u w.total hx le (before.trans_le past)
  obtain ⟨_,read⟩ := CLC.ack_load v u ack
  exact CLC.read_answer v u w.sch read

/-- **All threads of a cluster in one visit have one corner.** -/
theorem Whole.same_site (same : ℓ.clusters.clu t.1 = ℓ.clusters.clu t'.1) (role : View.assigned t d) (role' : View.assigned t' d')
    (at_ : v.Within t i k) (live : k ≤ (runs t).length) (at' : v.Within t' i k') (live' : k' ≤ (runs t').length) : site v t i = site v t' i := by
  cases i with
  | zero =>
    have c := corner_cta h t.1.isLt
    have c' := corner_cta h t'.1.isLt
    rw [← same] at c'
    have p := pos_linearIndex (e := ℓ.grid) (p := (_,_,0)) c.inside.1 c.inside.2
    rw [← c.index,c'.index,pos_linearIndex (e := ℓ.grid) (p := (_,_,0)) c'.inside.1 c'.inside.2] at p
    simp only [Prod.mk.injEq,and_true] at p
    exact Prod.ext p.1.symm p.2.symm
  | succ i =>
    have r := w.replied (u := t.1) rfl role (by have := at_.bound; omega) (at_.lo.trans live)
    have r' := w.replied (u := t.1) same.symm role' (by have := at'.bound; omega) (at'.lo.trans live')
    change Defined.Tile.corner _ = Defined.Tile.corner _
    rw [CLC.unambiguous v t.1 r.1 r'.1]

/-- A visit's corner is that of a cluster whose work the thread was given. -/
theorem Whole.worksAt (role : View.assigned t d) (at_ : v.Within t i k) (live : k ≤ (runs t).length) :
    ∃ C, Works v t C i ∧ Corner ℓ C (site v t i).1 (site v t i).2 := by
  cases i with
  | zero => exact ⟨_,.own rfl,corner_cta h t.1.isLt⟩
  | succ i =>
    have bound := at_.bound
    obtain ⟨D,R⟩ := CLC.responses v t.1 w.sch
    have r := w.replied (u := t.1) rfl role (by omega) (at_.lo.trans live)
    obtain ⟨le,eq⟩ := R.correct r
    have more : ((v.book t).raw i).testBit clcSuccess = true := by
      rw [← eq]
      refine (D.more i).mpr (lt_of_le_of_ne le fun e => ?_)
      have := (Iterations.common v w.sch w.total R (t := t) rfl role i (by omega) (at_.lo.trans live)).mpr e
      omega
    obtain ⟨o,yes⟩ := Option.isSome_iff_exists.mp (w.sch.1 _ _ _ _ r.1)
    cases o with
    | none => exact (no_cancel (K := ℓ.clusters) more yes).elim
    | some C =>
      refine ⟨C,.given (by omega) yes,?_⟩
      simp only [site,Defined.Tile.corner]
      rw [show ((v.book t).raw i).testBit 64 = true from more,ite_eq_left rfl]
      exact corner_answer h yes

/-- **Two visits with the same half tile** are the same visit of one CTA, by whichever thread. -/
theorem Whole.same_visit (role : View.assigned t d) (role' : View.assigned t' d') (at_ : v.Within t i k) (lt : k < (runs t).length)
    (at' : v.Within t' i' k') (lt' : k' < (runs t').length)
    (eq : mine ℓ t.1 (site v t i).1 (site v t i).2 = mine ℓ t'.1 (site v t' i').1 (site v t' i').2) : t.1 = t'.1 ∧ i = i' := by
  obtain ⟨C,works,corner⟩ := w.worksAt role at_ lt.le
  obtain ⟨C',works',corner'⟩ := w.worksAt role' at' lt'.le
  have small (u : Nat) : (spot ℓ u).1 < 2 ∧ (spot ℓ u).2 < 2 := ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
  obtain ⟨ex,ey,ox,oy⟩ := tile_inj corner.even.1 corner.even.2 corner'.even.1 corner'.even.2
    ⟨(small _).1,(small _).2,(small _).1,(small _).2⟩ eq
  rw [← ex,← ey] at corner'
  obtain rfl := corner.unique corner'
  have one (clu : ℓ.clusters.clu t.1 = ℓ.clusters.clu t'.1) : t.1 = t'.1 :=
    Fin.ext (same_cta h t.1.isLt t'.1.isLt clu (Prod.ext ox oy))
  -- a cancelled cluster has no records
  have dead {s z : Thread ℓ} {n k : Nat} (lt : k < (runs z).length) (offer : CLC.offered v s.1 n ((v.book s).raw n))
      (yes : clcAnswer ℓ.clusters ((v.book s).raw n) = some (some (ℓ.clusters.clu z.1))) : False := by
    rw [(w.sch.2.2 _ _ _ ⟨_,0,offer,yes⟩).2 z rfl] at lt
    simp at lt
  cases works with
  | own e =>
    cases works' with
    | own e' => exact ⟨one (e.symm.trans e'),rfl⟩
    | given _ yes => exact (dead lt (w.replied (u := t'.1) rfl role' (by have := at'.bound; omega) (at'.lo.trans lt'.le)).1 (e ▸ yes)).elim
  | given _ yes =>
    have offer := (w.replied (u := t.1) rfl role (by have := at_.bound; omega) (at_.lo.trans lt.le)).1
    cases works' with
    | own e' => exact (dead lt' offer (e' ▸ yes)).elim
    | given _ yes' =>
      obtain ⟨who,when⟩ := (w.sch.2.2 _ _ _ ⟨_,0,offer,yes⟩).1 _ _
        ⟨_,0,(w.replied (u := t'.1) rfl role' (by have := at'.bound; omega) (at'.lo.trans lt'.le)).1,yes'⟩
      have clu : ℓ.clusters.clu t.1 = ℓ.clusters.clu t'.1 := by
        have a := local_to h t.1 (manager 0)
        have b := local_to h t'.1 (manager 0)
        unfold InCluster at a b
        exact a.symm.trans ((congrArg (fun s : Thread ℓ => ℓ.clusters.clu s.1) who.symm).trans b)
      have cta := one clu
      refine ⟨cta,?_⟩
      obtain ⟨u,_⟩ := t'
      obtain rfl : t.1 = u := cta
      exact congrArg (·+1) ((Scheduler.pos_inc _ _).injective (Nat.add_right_cancel when)).symm

/-- **Where a strip's copy starts**: the strip's first column and the tile's first row, in elements. -/
theorem Whole.strip_corner (four : 4 ≤ t.2.val/32) (at_ : v.Within t i k) (lt : k < (runs t).length) {z : Nat × Nat} {s : Nat}
    (tile : mine ℓ t.1 (site v t i).1 (site v t i).2 = z) (hs : s < 4) (pc : ((v.run t).st k).pc = shipPC s) :
    ((v.run t).st k).regs (column s) = some (128*z.2+32*s) ∧ ((v.run t).st k).regs 1040 = some (128*z.1) ∧ ((v.run t).st k).regs 235 = some 0 :=
  Defined.strip_corner v lt.le (w.ready lt.le) w.total w.sch (Cells.epilogue h four) at_ tile (by clear * - hs; interval_cases s <;> decide) pc

end Lachesis.Gemm.Output
