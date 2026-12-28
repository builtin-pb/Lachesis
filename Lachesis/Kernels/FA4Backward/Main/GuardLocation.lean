import Kernels.FA4Backward.GlobalFeed

/-! # Identifying the local namespace of a performed memory operation

Private locations retain their launch number. An issue in the main
launch can reach argument bytes in a quiet instruction, the shared
array, tensor cells or a resource determined by the issuing CTA. -/

namespace Lachesis.Backward.Main.Guard
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host


private theorem copy {src dst mb fill : List Place} {v y : Val}
    (hs : st ∈ (tileRec src dst mb fill n v y).unit) (hu : b ∈ st)
    (srcGlobal : ∀ l ∈ src, H.X.space l = .global)
    (dstLocal : ∀ l ∈ dst, internalLoc t l)
    (mbLocal : ∀ l ∈ mb, internalLoc t l)
    (fillLocal : ∀ l ∈ fill, internalLoc t l)
    (hit : l ∈ b.fp) (priv : H.X.space l ≠ .global) : internalLoc t l := by
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_append.mp hu with hu|hu
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact (priv (srcGlobal _ hit)).elim
    · exact dstLocal _ hit
    exact mbLocal _ hit
  split at hu
  · simp at hu
  obtain rfl := List.mem_singleton.mp hu
  exact fillLocal _ hit

private theorem unit (h : Active D t) (ok : H.Sound)
    (hr : (H.runs t)[i]? = some r') (pe : H.Present t i)
    (hs : st ∈ r'.unit) (hu : b ∈ st) (mem : l ∈ b.fp)
    (priv : H.X.space l ≠ .global) : internalLoc t l := by
  obtain ⟨_,f⟩ := Reduction.classify h ok
  rcases f hr pe with q|⟨_,_,oth,form⟩|⟨_,_,_,_,s,form⟩
  · rw [Internal.quiet q] at hs
    cases hs
  · rcases oth.traffic h form with yes|load
    · exact yes.2 _ hs _ hu _ mem
    rcases load with ⟨_,_,_,_,valid,form⟩|⟨_,_,_,_,_,_,_,form⟩
    · obtain ⟨⟨_,rfl⟩,_⟩ := form
      unfold Tile.record at hs
      exact copy hs hu (Load.tensor_global h valid H)
        (fun _ d => Internal.shared _ (Tile.footprint.mp (.inl d))) Internal.shared
        (fun _ d => Internal.shared _ (Tile.footprint.mp (.inr d))) mem priv
    obtain ⟨⟨_,rfl⟩,_⟩ := form
    unfold Load.record at hs
    exact copy hs hu (Load.local_global D t H _ _)
      Internal.shared Internal.shared (by simp) mem priv
  obtain ⟨_,_,_,_,_,rfl⟩ := s.resolve h form
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_cons.mp hu with rfl|hu
  · exact Internal.shared _ mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
  exact (priv (Load.local_global D t H _ _ _
    (List.mem_of_mem_drop (List.mem_of_mem_take mem)))).elim

private theorem raw (t : S.Thread) (eq : (I).byte (some t.1.val,z') = l)
    (tag : l.1 = some 1) : l = (some t.1.val,z') := by
  by_cases heap : ∃ i j, z' = .heap i j
  · obtain ⟨i,j,rfl⟩ := heap
    rw [Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt)] at eq
    rw [← eq] at tag; contradiction
  push Not at heap
  rwa [Launches.byte_own heap,eq_comm] at eq

theorem private_use (D : Setup S) (ok : H.Sound) (ni : ¬H.X.IsInit e) (hi : H.X.In e l)
    (tag : l.1 = some 1) :
    (∃ t, Active D t ∧ internalLoc t l) ∨
      H.X.space l = .param ∧ S.prog.init l ≠ .leftover ∧ H.X.Data e := by
  have priv : H.X.space l ≠ .global := by
    intro sp
    obtain ⟨_,_,rfl⟩ := History.heap_place D ok ni hi sp
    contradiction
  have which := (Option.some.inj ((History.private_tag ni hi priv).symm.trans tag))
  obtain ⟨t,who,eq⟩ := H.issuer ni
  have h : Active D t := ⟨eq.symm.trans which⟩
  cases he : H.X.ev e with
  | init => exact (ni ⟨_,_,he⟩).elim
  | own =>
    obtain ⟨_,_,_,_,ev,hy⟩ := H.thread_event who ⟨_,_,_,_,he⟩
    simp only [ownAt,Option.bind_eq_some_iff] at hy
    obtain ⟨r,hr,st,hs,hj⟩ := hy
    have hm := List.mem_of_getElem? hs
    have mem := List.mem_of_getElem? hj
    obtain ⟨_,f⟩ := Reduction.classify h ok
    rcases f hr ⟨e,_,_,ev⟩ with q|⟨_,_,oth,form⟩|⟨_,_,_,_,s,form⟩
    · have aux := Auxiliary.quiet D q ev (List.mem_flatten.mpr ⟨_,hm,mem⟩) hi
      rcases q with rfl|⟨_,ys,head,fetch⟩
      · cases hm
      rw [head] at hm
      obtain rfl := List.mem_singleton.mp hm
      obtain ⟨_,_,_,_,_,rfl⟩ := fetch _ mem
      have data : H.X.Data e := Data.read ev
      rcases aux with ⟨sp,_,init⟩|⟨_,slot⟩
      · exact .inr ⟨sp,init,data⟩
      have obj := (slot (.inl (by simp [Exec.Reads,acc?,ev,Fields.read,Op.reads]))).1
      rw [data.1] at obj; contradiction
    · rw [In,fp_own ev] at hi
      obtain ⟨⟨p,z⟩,hit,eq⟩ := List.mem_map.mp hi
      obtain rfl := H.own_launch (List.mem_of_getElem? hr) hm mem hit
      rw [raw t eq tag]
      rcases oth.traffic h form with yes|load
      · exact .inl ⟨t,h,(yes.1 st hm _ mem).2 _ hit⟩
      rw [load.own] at hm
      obtain rfl := List.mem_singleton.mp hm
      obtain rfl := List.mem_singleton.mp mem
      cases hit
    obtain ⟨_,_,_,_,_,rfl⟩ := s.resolve h form
    obtain rfl := List.mem_singleton.mp hm
    obtain rfl := List.mem_singleton.mp mem
    simp [In,fp_own ev,Ev.fp] at hi
  | unit o b =>
    obtain ⟨_,_,_,named,_⟩ := H.graph
    obtain ⟨t',i,j,k,r,b₀,_,hr,hb,iss,eff⟩ := Prog.unit_name named he
    have v := named o
    rw [iss,Prog.evAt] at v
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp v
    have ho := Prog.ev_own named iss hy
    simp only [thOf,he,ho,Option.some.injEq] at who
    subst t'
    obtain ⟨st,hs,hu⟩ := Option.bind_eq_some_iff.mp hb
    rw [In,fp_unit he] at hi
    simp only [Lachesis.Access.mk.injEq] at eff
    rw [eff.1] at hi
    obtain ⟨⟨p,z⟩,mem,eq⟩ := List.mem_map.mp hi
    obtain rfl := H.unit_launch (List.mem_of_getElem? hr) (List.mem_of_getElem? hs)
      (List.mem_of_getElem? hu) mem
    rw [raw t eq tag] at priv ⊢
    exact .inl ⟨t,h,unit h ok hr ⟨_,_,_,ho⟩ (List.mem_of_getElem? hs)
      (List.mem_of_getElem? hu) mem priv⟩

end Lachesis.Backward.Main.Guard
#print axioms Lachesis.Backward.Main.Guard.private_use
