import Kernels.FA4Backward.Stream
import Kernels.FA4Backward.Layout
import Kernels.FA4Backward.Atomic
import Kernels.FA4Backward.Sum
import Kernels.FA4Backward.Numbers

/-! # Bind the unordered sum to the host stream

The two inputs to this argument are the events found by following producers
and the list of possible writers obtained by inverting an arbitrary event.
The latter only needs to identify a clearing thread or a producer. It does
not need a coherence argument. -/

namespace Lachesis.Backward.History
open Front Exec

variable {S : Launches}
  (H : History S) {c : Call} {A M Q K V : Launched}
  {a : KLaunch} {y : Cell} {ls : List Loc}

theorem global (l : Loc) : H.X.space (none,l) = .global := by
  obtain ⟨_,_,_,_,_,_,_,sp,_⟩ := H.graph
  rw [sp]; rfl

theorem heap (t : S.Thread) (i j : Nat) :
    H.X.space (some t.1.val, .heap i j) = .global := by
  obtain ⟨_,_,_,_,_,_,_,sp,_⟩ := H.graph
  rw [sp]
  simp only [Launches.prog, Option.bind_some, List.getElem?_eq_getElem t.1.isLt]
  rfl

/-- One lane issues the bulk instruction, with the given element of the
source read as the addend. The old word is unrestricted. -/
def Contribution (ls : List Loc) (block val : Nat) (e : H.E) : Prop :=
  ∃ t : S.Thread, ∃ n u ld v z j, (t.1.val,t.2.1.val) = (1,block) ∧
    H.X.ev u = .own t (t,n) 0 (.issue .bulkGroup) ∧
    H.X.ev e = .unit u (Bulk.update ld add v z j) ∧
    Bulk.word ld j = ls.map (some 1, ·) ∧ v.part 32 j = some val

def Clear (l : Loc) (z : H.E) : Prop :=
  H.X.Writes z ∧ ¬H.X.IsInit z ∧ H.X.In z (none,l) ∧ H.X.wv z = .num 0 ∧
    ∃ t, H.X.thOf z = some t ∧ t.1.val = 0

variable {block val : Nat} {e z : H.E} {l : Loc}

theorem clear_cta (hz : H.Clear l z) (own : H.X.IsThread z) : (H.X.ctaOf z).1 = 0 := by
  obtain ⟨_,_,_,_,t,ht,ts⟩ := hz
  obtain ⟨_,_,_,_,ev⟩ := own
  obtain ⟨_,_,_,_,_,ct,_⟩ := H.graph
  rw [ctaOf,ev,ht,ct]
  exact ts

theorem contribution (inv : Invocation c A M Q K V) (hs : S.launches = [A,M,Q,K,V])
    (bytes : bytesAt A.ℓ (accumulator c y) 4 = some ls)
    (he : H.Contribution ls block val e) :
    H.X.ctaOf e = (1,block) ∧ H.X.fp e = ls.map (none, ·) ∧
    (∀ z l, H.Clear l z → H.X.Cause z e) ∧
    ∃ u ld v z j, H.X.ev e = .unit u (Bulk.update ld add v z j) ∧
      v.part 32 j = some val := by
  obtain ⟨t,i,u,ld,v,old,j,ht,hu,he,raw,part⟩ := he
  have launch := (Prod.mk.inj ht).1
  have hg (p) (hp : p ∈ Bulk.word ld j) : H.X.space p = .global := by
    rw [raw,← launch] at hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    obtain ⟨k,o,rfl⟩ := bytesAt.heap bytes hb
    exact H.heap t k o
  have hc := Bulk.cta hu he hg
  obtain ⟨_,_,_,_,_,ct,_⟩ := H.graph
  rw [ct] at hc
  have hcta := hc.trans ht
  refine ⟨hcta,?_,?_,u,ld,v,old,j,he,part⟩
  · rw [(Bulk.update_mem he).2.2,raw,← launch]
    exact inv.mapped_bytes hs bytes t.1
  rintro z l ⟨_,_,_,_,s,hz,hsz⟩
  have op : H.X.asyncOp u = some .bulkGroup := by rw [asyncOp,hu]
  have np := Bulk.update_global he op hg
  apply H.visible inv hs (t := t) (u := s) (by omega) hz (fun hn => H.unit_start hn hu he)
    (by rw [hcta,launch]) _ (by simp [np])
  refine ⟨by rw [tcgen05,he],?_⟩
  intro f h
  simp only [issueOf,he,Option.some.injEq] at h
  subst f
  exact ⟨by rw [tcgen05,hu]; rfl, by rw [obj,acc?,he]; rfl⟩

/-- At each byte only preprocessing and the identified reductions can
write. On completion there is a clearing write to every Q byte. -/
def Covers (c : Call) (y : Cell) (ls : List Loc) (ev : Nat → H.E) : Prop :=
  ∀ l ∈ ls, ∃ z,
    (y.x = .q → H.Clear l z ∧ H.X.IsThread z) ∧
    ∀ e, H.X.Writes e → ¬H.X.IsInit e → H.X.In e (none,l) →
      e ∈ (labels c y).map ev ∨ y.x = .q ∧ e = z

theorem collected {ds : List KDecoded} (inv : Invocation c A M Q K V)
    (hs : S.launches = [A,M,Q,K,V]) (ha : S.Admits ds)
    (ex : S.prog.Executes H.runs H.X)
    (hy : y.Valid c) (bytes : bytesAt A.ℓ (accumulator c y) 4 = some ls)
    {ev : Nat → H.E} {w : Nat → Nat}
    (prod : ∀ p ∈ labels c y, H.Contribution ls (writer c y p) (w p) (ev p))
    (all : H.Covers c y ls ev) :
    ∃ r, Collected c A.ℓ H.X y w r ∧ Final A.ℓ H.X (accumulator c y) 4 r := by
  have facts (p) (hp : p ∈ labels c y) := H.contribution inv hs bytes (prod p hp)
  apply Collect.collect (ev := ev) H.ok inv.sizes bytes (fun l _ => H.global l)
  · intro p hp
    exact ⟨(facts p hp).1,(facts p hp).2.1,(facts p hp).2.2.2⟩
  · apply (Bulk.contributors (G := H.X) (raw := ls.map (some 1, ·))
      (ps := labels c y) (ev := ev) ?_).2
    intro p hp
    obtain ⟨_,_,u,ld,v,z,j,_,hu,he,raw,_⟩ := prod p hp
    exact ⟨u,ld,add,v,z,j,he,by rw [asyncOp,hu],raw⟩
  intro l hl
  obtain ⟨z,clear,only⟩ := all l hl
  dsimp only
  split
  · next h =>
    obtain ⟨hz,oz⟩ := clear h
    have z0 := H.clear_cta hz oz
    have miss : z ∉ (labels c y).map ev := by
      intro mem
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
      rw [(facts p hp).1] at z0; cases z0
    refine ⟨z,⟨hz.1,hz.2.1,hz.2.2.1,miss⟩,hz.2.2.2.1,z0,?_,?_⟩
    · rintro e ⟨hw,hn,hi,nm⟩
      exact ((only e hw hn hi).resolve_left nm).2
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact (facts p hp).2.2.1 z l hz
  · next h =>
    refine ⟨fun e he => h (((only e he.1 he.2.1 he.2.2.1).resolve_left he.2.2.2).1),?_⟩
    obtain ⟨lo,hi⟩ := Layout.accumulator_range inv.sizes (Layout.stored hy)
    let off := accumulator c y - c.base (.accum y.x)
    have eq : c.base (.accum y.x) + off = accumulator c y := Nat.add_sub_of_le lo
    rw [← eq] at bytes
    exact inv.zero_events hs ha h (by omega) bytes ex l hl

/-- It suffices to follow the postprocessing read from the last value.
No program-chosen order occurs in the caller's error test. -/
theorem gradient {ds : List KDecoded} (inv : Invocation c A M Q K V)
    (hs : S.launches = [A,M,Q,K,V]) (ha : S.Admits ds)
    (ex : S.prog.Executes H.runs H.X) {T : Table} (stat : Statistics c A.ℓ H.X T)
    (hy : y.Valid c) (bytes : bytesAt A.ℓ (accumulator c y) 4 = some ls)
    {ev : Nat → H.E} {w : Nat → Nat}
    (prod : ∀ p ∈ labels c y, H.Contribution ls (writer c y p) (w p) (ev p) ∧
      Partial c A.ℓ T y p (w p))
    (all : H.Covers c y ls ev)
    (post : ∀ r, Final A.ℓ H.X (accumulator c y) 4 r →
      ∃ z, Converts y.x r z ∧ Final A.ℓ H.X (c.matrix (.result y.x) y.b y.h y.i y.e) 2 z) :
    GradientWord c A.ℓ H.X T y := by
  obtain ⟨r,coll,acc⟩ := H.collected inv hs ha ex hy bytes (fun p hp => (prod p hp).1) all
  obtain ⟨z,conv,out⟩ := post r acc
  exact stat.gradient inv.sizes hy (fun p hp => (prod p hp).2) coll acc conv out

end Lachesis.Backward.History

#print axioms Lachesis.Backward.History.gradient
