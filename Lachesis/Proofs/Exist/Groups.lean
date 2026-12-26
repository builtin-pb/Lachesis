import Proofs.Exist.MeetingScan
import Proofs.Exist.Noncta
import Proofs.Exist.AtBar

/-!
# Split the frontier by the words on which arrivals can interact

Choose one active thread per slot. A full warp that waits on a CTA
word joins every other such warp at that word. Every other warp can
be considered alone. The slots of different groups are disjoint, and
the only CTA words reserved for stalled reads belong to their own group.
-/

namespace Lachesis.Exist.Frontier

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} {a : Cut P} (F : Frontier a)

/-- One representative for every value in the image. -/
private theorem representatives {T V : Type} (f : T → V) (us : List T) :
    ∃ qs : List T, qs ⊆ us ∧ (qs.map f).Nodup ∧ ∀ u ∈ us, ∃ t ∈ qs, f u = f t := by
  induction us with
  | nil => exact ⟨[],by simp⟩
  | cons u us ih =>
    obtain ⟨qs,sub,nd,cover⟩ := ih
    by_cases h : f u ∈ qs.map f
    · obtain ⟨t,ht,he⟩ := List.mem_map.mp h
      exact ⟨qs,fun _ hx => List.mem_cons_of_mem u (sub hx),nd,
        List.forall_mem_cons.mpr ⟨⟨t,ht,he.symm⟩,cover⟩⟩
    · refine ⟨u :: qs,List.cons_subset_cons _ sub,List.nodup_cons.mpr ⟨h,nd⟩,?_⟩
      rw [List.forall_mem_cons]
      refine ⟨⟨u,List.mem_cons_self,rfl⟩,fun v hv => ?_⟩
      obtain ⟨t,ht,he⟩ := cover v hv
      exact ⟨t,List.mem_cons_of_mem u ht,he⟩

open Classical in
/-- The word at which a warp needs to be grouped with its peers. -/
private noncomputable def group (t : Th) :=
  if F.Full t then match F.duty t with
    | .cta b _ true => (P.env t).bar b
    | _ => a.slot t
  else a.slot t

private def zone (a : Cut P) (x : L) (qs : List Th) : Set L :=
  {l | (l = x ∧ ∃ c b, l = (P.env c).bar b) ∨ ∃ t ∈ qs, l = a.slot t}

private theorem group_cases {t : Th} (ht : t ∈ F.crew) :
    F.group t = a.slot t ∨ ∃ c b, F.group t = (P.env c).bar b ∧ F.AtBar c b true t := by
  unfold group
  split
  · rename_i full
    cases h : F.duty t with
    | cta b k wait =>
      cases wait with
      | false => exact .inl rfl
      | true => exact .inr ⟨t,b,rfl,ht,full,b,rfl,by simp [count,h]⟩
    | _ => exact .inl rfl
  · exact .inl rfl

private theorem alone (geo : Basis P) (hc : Counts P)
    (good : ∀ u ∈ F.crew, F.Good u) {t : Th} (ht : t ∈ F.crew)
    (solo : F.group t = a.slot t) :
    (Grows a ∨ Faults a) ∨ Parked a F.offers {u | u ∈ F.lanes t} {a.slot t} := by
  by_cases full : F.Full t
  · have start := F.sync good ht full
    by_cases cta : ∃ b k wait, F.duty t = .cta b k wait
    · obtain ⟨b,k,wait,h⟩ := cta
      cases wait with
      | true =>
        rw [group,ite_eq_left full,h] at solo
        exact (geo.meet_bar t _ _ t b solo.symm).elim
      | false =>
        have hb : F.AtBar t b false t := ⟨ht,full,b,rfl,by simp [count,h]⟩
        exact .inl (F.arrive_now geo hc good hb (start _ (by rw [a.fresh_value (F.present _ ht).named])))
    · exact F.noncta geo hc good ht full (fun b k w h => cta ⟨b,k,w,h⟩) start
  · exact .inr (F.incomplete good ht full)

private theorem grouped (geo : Basis P) (hc : Counts P)
    (good : ∀ u ∈ F.crew, F.Good u)
    {x : L} {qs : List Th} (ne : qs ≠ []) (nd : (qs.map a.slot).Nodup)
    (all : ∀ t ∈ qs, t ∈ F.crew ∧ F.group t = x) :
    (Grows a ∨ Faults a) ∨ Parked a F.offers {u | u ∈ qs.flatMap F.lanes} (zone a x qs) := by
  by_cases bar : ∃ c b, x = (P.env c).bar b
  · obtain ⟨c,b,rfl⟩ := bar
    have atBar (t) (ht : t ∈ qs) : F.AtBar c b true t := by
      obtain ⟨mem,eq⟩ := all t ht
      rcases F.group_cases mem with hs | ⟨c',b',he,ok⟩
      · exact (geo.meet_bar t _ _ c b (hs.symm.trans eq)).elim
      · obtain ⟨ht,full,j,word,duty⟩ := ok
        exact ⟨ht,full,j,word.trans (he.symm.trans eq),duty⟩
    have hz : zone a ((P.env c).bar b) qs = {l | l = (P.env c).bar b ∨ ∃ t ∈ qs, l = a.slot t} := by
      ext l
      exact or_congr ⟨And.left,fun h => ⟨h,c,b,h⟩⟩ Iff.rfl
    rw [hz]
    refine F.at_word geo hc good nd atBar (fun rs sub => F.joined good ((sub.map _).nodup nd) ?_)
    intro t ht
    have h := atBar t (sub.subset ht)
    exact ⟨h.1,h.2.1⟩
  · have slot (t) (ht : t ∈ qs) : F.group t = a.slot t ∧ a.slot t = x := by
      obtain ⟨mem,eq⟩ := all t ht
      rcases F.group_cases mem with h | ⟨c,b,h,_⟩
      · exact ⟨h,h.symm.trans eq⟩
      · exact (bar ⟨c,b,eq.symm.trans h⟩).elim
    cases qs with
    | nil => contradiction
    | cons t qs =>
      have hs := slot t List.mem_cons_self
      have emp : qs = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro u hu
        exact (List.nodup_cons.mp nd).1
          (List.mem_map.mpr ⟨u,hu,(slot u (List.mem_cons_of_mem t hu)).2.trans hs.2.symm⟩)
      subst qs
      have hz : zone a x [t] = {a.slot t} := by
        ext l
        simp only [zone,Set.mem_ofPred_eq,List.mem_singleton,exists_eq_left,Set.mem_singleton_iff]
        exact ⟨fun h => h.resolve_left (fun ⟨he,hb⟩ => bar (he ▸ hb)),Or.inr⟩
      rw [hz,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact F.alone geo hc good (all t List.mem_cons_self).1 hs.1

theorem meetings (geo : Basis P) (hc : Counts P) :
    (Grows a ∨ Faults a) ∨ ∃ zone, Parked a F.offers (↑F.crew) zone ∧ ∀ l ∈ zone, ¬Byte P l := by
  by_cases go : Grows a ∨ Faults a
  · exact .inl go
  right
  have good (u) (hu : u ∈ F.crew) : F.Good u := by
    by_contra bad
    exact go (F.failed geo hc hu bad)
  obtain ⟨qs,sub,nd,cover⟩ := representatives a.slot F.crew.toList
  let keys := (qs.map F.group).toFinset
  let warps (x : L) := qs.filter fun q => F.group q = x
  let threads (x : L) := {u | u ∈ (warps x).flatMap F.lanes}
  let words (x : L) := zone a x (warps x)
  have mem (t x) : t ∈ warps x ↔ t ∈ qs ∧ F.group t = x := by simp [warps]
  have run (x) (hx : x ∈ keys) : Parked a F.offers (threads x) (words x) := by
    obtain ⟨t,ht,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have ne := List.ne_nil_of_mem ((mem t x).mpr ⟨ht,he⟩)
    have hnd : ((warps x).map a.slot).Nodup := (List.filter_sublist.map _).nodup nd
    exact (F.grouped geo hc good ne hnd (fun u hu =>
      ⟨Finset.mem_toList.mp (sub ((mem u x).mp hu).1),((mem u x).mp hu).2⟩)).resolve_left go
  have disjoint (x) (_ : x ∈ keys) (y) (_ : y ∈ keys) (ne : x ≠ y) :
      Disjoint (threads x) (threads y) ∧ Disjoint (words x) (words y) := by
    have separate (t) (ht : t ∈ warps x) (u) (hu : u ∈ warps y) : a.slot t ≠ a.slot u := by
      obtain ⟨ht,he⟩ := (mem t x).mp ht
      obtain ⟨hu,hf⟩ := (mem u y).mp hu
      intro eq
      obtain rfl := List.inj_on_of_nodup_map nd ht hu eq
      exact ne (he.symm.trans hf)
    constructor
    · apply Set.disjoint_left.mpr
      intro u hx hy
      obtain ⟨v,hv,h₁⟩ := List.mem_flatMap.mp hx
      obtain ⟨w,hw,h₂⟩ := List.mem_flatMap.mp hy
      exact separate v hv w hw ((F.slot _ _ h₁).symm.trans (F.slot _ _ h₂))
    · apply Set.disjoint_left.mpr
      rintro l (⟨hx,c,b,he⟩ | ⟨t,ht,he⟩) (⟨hy,c',b',hf⟩ | ⟨u,hu,hf⟩)
      · exact ne (hx.symm.trans hy)
      · exact geo.meet_bar u _ _ c b (hf.symm.trans he)
      · exact geo.meet_bar t _ _ c' b' (he.symm.trans hf)
      · exact separate _ ht _ hu (he.symm.trans hf)
  have all : {u | ∃ x ∈ keys, u ∈ threads x} = (↑F.crew : Set Th) := by
    ext u
    constructor
    · rintro ⟨x,_,hu⟩
      obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hu
      exact (F.mem.mp h).1
    · intro hu
      obtain ⟨t,ht,eq⟩ := cover u (Finset.mem_toList.mpr hu)
      exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem (f := F.group) ht),
        List.mem_flatMap.mpr ⟨t,(mem _ _).mpr ⟨ht,rfl⟩,F.mem.mpr ⟨hu,eq⟩⟩⟩
  have parked := Parked.collect keys threads words run disjoint
  rw [all] at parked
  refine ⟨_,parked,?_⟩
  rintro l ⟨x,_,⟨_,c,b,rfl⟩ | ⟨t,_,rfl⟩⟩ h
  · exact h.1 (geo.words.2.1 c b).1
  · exact h.1 (geo.words.1 t _ _).1

end Lachesis.Exist.Frontier
