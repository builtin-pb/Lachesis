import Kernels.FA4SplitContext.W15Returns
import Kernels.FA4SplitContext.W15Results

/-! # One phase at either mailbox word

Uniqueness comes from the issuing thread's ordered script. An idle
scheduler warp never arrives. The count-one word has one designated
publisher and the count-512 word has at most one arrival per thread.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Exec Prepare Classical
open Dispatch (Location)

variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j x b n m k s o : Nat} {z : State} {empty : Bool}
  {e q w : H.E} {v y : Val} {ev : Ev Location} {es : List (Entry Location)}

def Exact (P : Combine.Path H t es z n) : Prop :=
  (∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) → P.post = []

theorem Exact.bound {P : Combine.Path H t es z n} (ok : Exact P)
    (he : H.X.ev e = .own t (t,i) k ev) : i ≤ P.pre.length := by
  by_contra! lt
  exact post_of_later P he lt.le (ok (fun _ hr => H.visible_before he lt hr))

variable (F : Frame H) (D : Domains H) (G : Setup H)
include F D

theorem sender_live (ht : t.1.val = 1) (warp : t.2.2.val/32 = 15)
    (he : H.X.ev e = .own t (t,i) 0 (publishAt t.2.1.val empty v)) :
    t.2.1.val < c.tickets c.batch := by
  by_contra! ended
  obtain ⟨z,run⟩ := H.issued.1 t
  obtain ⟨P⟩ := segment (Tile.issued_idle H ht warp ended) run
  have ok : Exact P := resting F D ht warp P ended
  obtain ⟨_,_,eq,h⟩ := H.own he
  cases eq
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,hst,hq⟩ := Option.bind_eq_some_iff.mp h
  have mem : publishAt t.2.1.val empty v ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hst,List.mem_of_getElem? hq⟩
  obtain ⟨x,ord,_,hx,shape⟩ := Prepare.mark P hr (by rintro rfl; simp at mem) (ok.bound he)
  unfold publishAt at mem
  have len := (quiet_idle hx ord r shape _ mem rfl).1
  change 8 = 1 at len
  contradiction

include G

theorem at_most_one (ht : t.1.val = 1) (warp : t.2.2.val/32 = 15)
    (he : H.X.ev e = .own t (t,i) 0 (publishAt t.2.1.val empty v))
    (hw : H.X.ev w = .own t (t,n) 0 (publishAt t.2.1.val empty y)) : e = w := by
  obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket (sender_live F D ht warp he)
  obtain ⟨_,_,_,P,h⟩ := working F D G ht warp hb lo hi
  have ok : Exact P := h
  obtain ⟨mark,hr⟩ := release_mark P he (ok.bound he)
  obtain ⟨other,_⟩ := release_mark P hw (ok.bound hw)
  obtain rfl : i = n := by
    rcases lt_trichotomy i n with lt|eq|lt
    · exact (Nat.lt_irrefl _ ((positions mark other (order ..)).mp lt)).elim
    · exact eq
    exact (Nat.lt_irrefl _ ((positions other mark (order ..)).mp lt)).elim
  exact H.singleton hr he hw

theorem full_count (x : Nat) : (arrivals H x false).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro e he w hw
  obtain ⟨t,i,v,ht,tx,pick,ev⟩ := mem_arrivals.mp he
  obtain ⟨u,n,y,hu,ux,lead,ew⟩ := mem_arrivals.mp hw
  have atT : Chosen S f x t := ⟨ht,tx,pick rfl⟩
  have atU : Chosen S f x u := ⟨hu,ux,lead rfl⟩
  obtain rfl := atT.unique atU
  subst x
  exact at_most_one F D G ht (pick rfl).1 (empty:=false) (v:=v) (y:=y) ev ew

variable (R : Returns H)
include R

theorem return_unique (ht : t.1.val = 1) (he : Return H t e) (hw : Return H t w) : e = w := by
  by_cases warp : t.2.2.val/32 = 15
  · obtain ⟨_,v,ev⟩ := he
    obtain ⟨_,y,ew⟩ := hw
    exact at_most_one F D G ht warp (empty:=true) (v:=v) (y:=y) ev ew
  exact R.single t ht warp _ _ he hw

theorem empty_image (x : Nat) :
    let idx := fun e => ((H.X.thOf e).map (fun t => t.2.2.val)).getD 512
    Set.InjOn idx (↑(arrivals H x true)) ∧
    ∀ l, l ∈ (arrivals H x true).image idx ↔
      ∃ t : S.Thread, t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val=l ∧ ∃ w, Return H t w := by
  constructor
  · intro e he w hw same
    obtain ⟨t,i,v,ht,tx,_,ev⟩ := mem_arrivals.mp he
    obtain ⟨u,n,y,hu,ux,_,ew⟩ := mem_arrivals.mp hw
    simp only [thOf,ev,ew,Option.map_some,Option.getD_some] at same
    obtain rfl := AllReduce.thread_ext (ht.trans hu.symm) (tx.trans ux.symm) same
    subst x
    exact return_unique F D G R ht ⟨_,_,ev⟩ ⟨_,_,ew⟩
  intro l
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨t,i,v,ht,tx,_,ev⟩ := mem_arrivals.mp hw
    subst x
    exact ⟨t,ht,rfl,by simp [thOf,ev],w,i,v,ev⟩
  rintro ⟨t,ht,rfl,rfl,w,i,v,ev⟩
  exact ⟨w,mem_arrivals.mpr ⟨_,_,_,ht,rfl,by simp,ev⟩,by simp [thOf,ev]⟩

theorem empty_count (x : Nat) : (arrivals H x true).card ≤ 512 ∧
    ((arrivals H x true).card = 512 ↔
      ∀ l < 512, ∃ t : S.Thread, t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val=l ∧ ∃ w, Return H t w) := by
  obtain ⟨inj,mem⟩ := empty_image F D G R x
  rw [← Finset.card_image_of_injOn inj]
  let idx := fun e => ((H.X.thOf e).map (fun t => t.2.2.val)).getD 512
  let lanes := (arrivals H x true).image idx
  have sub : lanes ⊆ Finset.range 512 := by
    intro l hl
    obtain ⟨t,ht,_,rfl,_⟩ := (mem l).mp hl
    exact Finset.mem_range.mpr (Tile.limits H ht).2
  have size := Finset.card_le_card sub
  rw [Finset.card_range] at size
  refine ⟨size,?_⟩
  constructor
  · intro eq l hl
    have same := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_range]; exact eq.ge)
    exact (mem l).mp (show l ∈ lanes by rw [same]; exact Finset.mem_range.mpr hl)
  intro all
  have same : lanes = Finset.range 512 := Finset.Subset.antisymm sub
    (fun l hl => (mem l).mpr (all l (Finset.mem_range.mp hl)))
  change lanes.card = 512
  rw [same,Finset.card_range]

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.full_count
#print axioms Lachesis.FA4SplitContext.W15.empty_count
