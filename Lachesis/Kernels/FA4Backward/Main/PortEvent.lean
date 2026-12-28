import Kernels.FA4Backward.Main.Port
import Kernels.FA4Backward.Main.LoadReadRaw
import Kernels.FA4Backward.Main.ReductionSource
import Kernels.FA4Backward.GlobalRace

/-! # The event of a checked operation

Op.mapR only renames an event. Heap remapping cannot place a byte
on a shared header. Apply both facts to arbitrary performed events,
including incomplete records and the remote unit of a multicast. -/

namespace Lachesis.Backward.Main.Port
open Front Setup Exec Script

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {r : Record} {i lo : Nat} {ps : Nat → Prop} {e : H.E}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

def key (H : History S) (e : H.E) := (H.X.acc? e).bind (fun a => tag a.2)

theorem object {U p} {op : Op U p} (h : tag op = some true) : op.obj := by
  cases op with
  | read _ u _ => cases u with
    | test c | wait c => cases c <;> first | rfl | cases h
    | _ => cases h
  | rmw _ u _ _ => cases u <;> first | rfl | cases h
  | _ => cases h

theorem obj (h : key H e = some true) : H.X.obj e := by
  unfold key at h
  obtain ⟨⟨p,a⟩,ev,ok⟩ := Option.bind_eq_some_iff.mp h
  rw [Exec.obj,ev]
  exact object ok

theorem update (h : H.X.mbUpdate e) : key H e = some true ∧ H.X.Writes e := by
  unfold mbUpdate upd? at h
  unfold key
  cases he : H.X.acc? e with
  | none => simp [he] at h
  | some a =>
    obtain ⟨p,a⟩ := a
    cases a with
    | rmw _ u _ _ =>
      simp only [he,Option.some.injEq] at h
      rcases h with ⟨_,_,rfl⟩ | rfl
      all_goals exact ⟨rfl,by unfold Writes; rw [he]; split <;> trivial⟩
    | _ => simp [he] at h

theorem mapped {k fp} (h : check ps lo k fp) :
    check ps lo k (fp.map (I).byte) := by
  rcases k with _|(_|_)
  · change ∀ l ∈ fp.map (I).byte, clear lo l
    rintro ⟨o,l⟩ hit
    by_cases n : ∀ i j, l ≠ Loc.heap i j
    · have lone : (I).Lone (o,l) := Launches.lone n
      exact h _ (lone.mem.mp hit)
    push Not at n
    obtain ⟨_,_,rfl⟩ := n
    trivial
  · exact False.elim h
  obtain ⟨c,p,hp,rfl⟩ := h
  rw [Reduction.shared_map]
  exact barrier hp

theorem performed (atI : AtIssue H t i e) (hr : (H.runs t)[i]? = some r)
    (ok : Good ps lo r) : check ps lo (key H e) (H.X.fp e) := by
  rcases atI.raw hr with ⟨k,j,x,hit,he⟩|⟨o,u,j,x,b,op,_,_,hit,he,name,eq⟩
  · obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hit
    have tagEq : key H e = own x := by
      cases x <;> simp only [key,acc?,he,Option.bind_some,Option.bind_none,own,rename]
    rw [tagEq,fp_own he]
    exact mapped (ok.1 _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx))
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hit
  have tagEq := congrArg tag eq
  rw [rename,rename] at tagEq
  rw [key,acc?,he,fp_unit he]
  change check ps lo (tag op) (b.fp.map (I).byte)
  rw [tagEq]
  exact mapped (ok.2 _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx))

theorem source (ni : ¬H.X.IsInit e) (which : (H.X.ctaOf e).1 = 1) (D : Setup S) :
    ∃ t, Active D t ∧ ∃ i r, H.Present t i ∧ (H.runs t)[i]? = some r ∧ AtIssue H t i e := by
  obtain ⟨t,who,eq⟩ := H.issuer ni
  refine ⟨t,⟨eq.symm.trans which⟩,?_⟩
  cases he : H.X.ev e with
  | init => exact (ni ⟨_,_,he⟩).elim
  | own =>
    obtain ⟨i,k,j,y,ev,hj⟩ := H.thread_event who ⟨_,_,_,_,he⟩
    obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp (show ((H.runs t)[i]?).bind
      (fun s => s.own[k]? >>= (·[j]?)) = some y by simpa [ownAt,Option.bind_assoc] using hj)
    exact ⟨i,r,⟨_,_,_,ev⟩,hr,_,_,_,ev,.inl rfl⟩
  | unit o b =>
    obtain ⟨_,_,_,named,_⟩ := H.graph
    obtain ⟨t',i,j,k,r,b₀,_,hr,_,iss,_⟩ := Prog.unit_name named he
    have v := named o
    rw [iss,Prog.evAt] at v
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp v
    have ho := Prog.ev_own named iss hy
    simp only [thOf,he,ho,Option.some.injEq] at who
    subst t'
    exact ⟨i,r,⟨_,_,_,ho⟩,hr,_,_,_,ho,.inr (by rw [issueOf,he])⟩

theorem quiet (q : Quiet t r) : Good (fun _ => False) 1024 r := by
  rcases q with rfl|⟨hu,st,hs,formed⟩
  · simp [Good]
  refine ⟨?_,by simp [hu]⟩
  intro ys hy x hx
  rw [hs] at hy
  obtain rfl := List.mem_singleton.mp hy
  obtain ⟨v,_,o,w,val,rfl⟩ := formed x hx
  change ∀ l ∈ History.paramBytes t.1.val v o w, clear 1024 l
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  trivial

end Lachesis.Backward.Main.Port
#print axioms Lachesis.Backward.Main.Port.performed
