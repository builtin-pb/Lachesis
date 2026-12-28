import Kernels.FA4SplitContext.InputMailbox

/-! # Only a lane that has already returned from a wait may read the payload -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Exec W15
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x i j o k pc : Nat}
  {r : Record} {q e z : H.E} {l : Location} {b : Access Location H.E .unit}
  {y : Access Location Empty .thread}
  (F : Frame H) (D : Domains H) (G : Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
local notation "byte" => Corr.Fix.Output.atByte

private theorem first_wait (L : Visit.Lane H t) {odd : Bool} (h : Hearing H t i odd e) :
    ∃ j ≤ i, ∃ w, Hearing H t j false w := by
  induction i using Nat.strong_induction_on generalizing e odd with
  | ind i ih =>
    cases eq : Visit.ord H t i with
    | zero =>
      have par := L.consumer.parity h
      rw [eq] at par
      subst odd
      exact ⟨_,le_rfl,_,h⟩
    | succ m =>
      obtain ⟨j,hj,b,w,visit,_⟩ := L.consumer.earlier h eq
      obtain ⟨k,le,w,took⟩ := ih j hj visit
      exact ⟨k,by omega,w,took⟩

private theorem opened (other : ¬ scheduler pc) (site : Opens pc) : 0<Visit.phase pc := by
  have table : [359,736,1304,2153,3309,5300].all (fun k =>
      scheduler k || Nat.blt 0 (Visit.phase k)) = true := by decide
  exact Nat.blt_eq.mp ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp table _ site)).resolve_left other)

include F in
theorem consumer (ht : t.1.val=1) (warp : t.2.2.val/32 ≠ 15)
    (ev : H.X.ev e=.own t (t,i) k (.acc y)) (rd : H.X.Reads e)
    (hit : l ∈ y.fp) (hl : l ∈ shared x 2384 16) : Reading H x e := by
  obtain ⟨r,hr,mem⟩ := Check.occurs ev
  obtain ⟨s,at_⟩ := Visit.at_record F ht warp ev hr (Check.observed hit (.inl hl) mem)
  obtain ⟨_,_,eq,h⟩ := H.own ev
  cases eq
  rw [ownAt,hr,Option.bind_some] at h
  obtain ⟨_,hs,hj⟩ := Option.bind_eq_some_iff.mp h
  have kind := at_.check.own hs _ (List.mem_of_getElem? hj)
  obtain ⟨j,hj,rfl⟩ := shared_byte hl
  cases kind with
  | safe away => exact (away _ hit _ _ (by omega) (by omega) rfl).elim
  | init b | publish b | sample b =>
    obtain ⟨u,hu,eq⟩ := shared_byte hit
    cases b <;> simp [offset] at eq <;> omega
  | @payload k o op lo hi aligned _ read =>
    obtain ⟨u,hu,eq⟩ := shared_byte hit
    simp at eq
    obtain ⟨site,v,rfl⟩ := read (by simpa [Exec.Reads,acc?,ev] using rd)
    have yes := opened at_.other site
    obtain ⟨m,lt,odd,w,heard,_⟩ := at_.pos.past.heard yes
    obtain ⟨n,le,q,r,listen⟩ := first_wait (Visit.lane F ht warp) heard
    refine ⟨t,i,k,(o-2384)/4,v,n,q,r,ht,eq.1.symm,by omega,by omega,?_,?_⟩
    · rw [← eq.1.symm,show 2384+4*((o-2384)/4)=o by omega]
      exact ev
    rw [← eq.1.symm]
    exact listen

include F D G R U in
theorem payload : OtherReaders H := by
  intro x hx l hl e rd ni hit
  obtain ⟨j,hj,rfl⟩ := shared_byte hl
  obtain ⟨t,i,k,_,b,ht,ev,_,raw⟩ := mailbox F D G R U (by omega) (by omega) ni hit (.inl rd)
  by_cases warp : t.2.2.val/32=15
  · exact .inr ⟨t,i,k,b,ht,warp,ev⟩
  exact .inl (consumer F ht warp ev rd raw (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.payload
