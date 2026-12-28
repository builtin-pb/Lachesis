import Kernels.FA4Backward.Main.TrafficSurvey
import Kernels.FA4Backward.Main.TrafficTurn
import Kernels.FA4Backward.Main.LoadReadShared

/-! # The shared data census, on every executed prefix -/

namespace Lachesis.Backward.Main.Traffic
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {a : Act}
  {H : History S} {e : H.E} {l : Place} {c p n i j k m x pc : Nat} {u : Told}
  {pos : S.Thread → Nat → Nat} {P : Place → Prop}


namespace Survey

theorem computePages (hw : 4 ≤ warp t ∧ warp t < 12) (le : k ≤ work D t) :
    Survey D t (Load.statBook D t).pre.length ((Load.statBook D t).page k) := by
  induction k with
  | zero =>
    intro j a m r h
    simp [Load.Book.page] at h
  | succ k ih =>
    have eq : ∀ b : Load.Book, b.page (k+1) = b.page k ++ b.turn k := by
      intro b
      rw [Load.Book.page,List.range'_concat,List.flatMap_append,List.flatMap_singleton,
        zero_add,one_mul]
      rfl
    rw [eq]
    refine join (ih (by omega)) ?_
    intro j a m r entry hs target
    change (Compute.iteration D t k)[j]? = some a at entry
    have op := ((Turn.script a (List.mem_of_getElem? entry)).fits hs).resolve_left target
    cases op with
    | stats => exact .load (.statistic hw le entry)
    | spill part lt => exact .turn hw le entry (.inl ⟨_,_,part,lt,rfl⟩)
    | copy => exact .turn hw le entry (.inr rfl)

theorem compute (hw : 4 ≤ warp t ∧ warp t < 12) :
    Survey D t (Load.lead D t).length (Compute.program D t) := by
  unfold Compute.program
  refine join (empty Turn.prepared) (join ?_ ?_)
  · have pages := computePages (D:=D) hw (Nat.le_refl _)
    simpa only [Load.statBook,List.length_append,Load.Book.page,Compute.iterations] using pages
  intro j a m r entry hs target
  have op := ((epilogue a (List.mem_of_getElem? entry)).fits hs).resolve_left target
  rw [show (Load.lead D t).length + (Compute.before t).length +
        (Compute.iterations D t 0 (work D t)).length = (Load.statBook D t).baseAt (work D t)
      by rw [Load.Book.baseAt,Load.statBook]; simp only [List.length_append]; rfl]
  cases op with
  | store => exact .load (.store hw entry)
  | reduce => exact .load (.reduce hw entry)

theorem body (h : Active D t) : Survey D t (Load.lead D t).length (role D t) := by
  unfold role
  split
  · intro j a m r entry hs target
    exact .query (by assumption) (((queries a (List.mem_of_getElem? entry)).fits hs).resolve_left target)
  split
  · exact compute (by omega)
  split
  · exact issuer (by assumption)
  split
  · exact loader h (by assumption)
  split
  · exact empty relay
  exact empty (Section.one .exit)

theorem lead (h : Active D t) : Survey D t 0 (Load.lead D t) := by
  intro j a m r entry hs target
  exfalso
  apply target
  apply skipped
  rcases Port.header entry with head|⟨i,p,b,_,early,rfl⟩
  · cases head with
    | start | fence =>
      obtain ⟨rfl,_⟩ := hs
      simp [Fits,Entry.start,Ev.fp]
    | elect =>
      obtain ⟨⟨_,rfl⟩,_⟩ := hs
      exact synced (by simp [Ev.fp])
    | broadcast =>
      obtain ⟨_,rfl⟩ := hs
      exact shuffled
    | send | recv =>
      obtain ⟨⟨_,rfl⟩,_⟩ := hs
      apply synced
      simp [Main.send,Main.recv,Ev.fp,Cluster.round_word h,Cluster.word,aux]
    | first =>
      obtain ⟨⟨_,rfl⟩,_⟩ := hs
      exact synced (by simp [regJoin,Ev.fp,aux])
  obtain ⟨rfl,_⟩ := hs
  simp [Fits,Main.seed,Ev.fp]
  exact fun _ _ hl => small (Init.valid_count (Init.marked early)).1 _ hl

theorem script (h : Active D t) : Survey D t 0 (actions D t) := by
  rw [show actions D t = Load.lead D t ++ role D t by rw [Load.lead,List.append_assoc]; rfl]
  exact join (lead h) (by rw [Nat.zero_add]; exact body h)

end Survey

theorem payload
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (ni : ¬H.X.IsInit e) (hi : H.X.In e (some 1,sm c p)) (low : 1024 ≤ p) :
    ∃ t j a m rec, Active D t ∧ Located D t j a ∧
      (H.runs t)[pos t j]? = some rec ∧ shape t a m rec ∧ AtIssue H t (pos t j) e := by
  have one : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (some 1,sm c p) := by unfold sm; infer_instance
  have which := (Option.some.inj (History.private_tag ni hi (by rw [Load.shared_space D]; decide))).symm
  obtain ⟨t,h,i,a,m,rec,entry,hr,hs,atI⟩ := observe emb ni hi (by simp [aux,sm_eq]; omega) which
  have site := Survey.script h entry hs (fun b => by
    have bad := visit hi atI hr b
    simp only [skip,sm_eq] at bad
    omega)
  rw [Nat.zero_add] at site
  exact ⟨t,i,a,m,rec,h,site,hr,hs,atI⟩

end Lachesis.Backward.Main.Traffic
#print axioms Lachesis.Backward.Main.Traffic.payload
