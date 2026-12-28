import Kernels.FA4SplitContext.W15Delivered

/-! # Induction over the counter's coherence order

Consider an increment with an in-range result, given in-range results
for all earlier increments. For the first visible increment in the
same lane the hypothesis therefore supplies a ticket. Its conditional
simulation precludes every other increment in the CTA. If there is no
visible singleton at that position the prediction is vacuous, and the
same simulation applies with ticket zero. -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Exec Prepare Classical

variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j x b n m k s o : Nat} {z : State}
  {e q w : H.E} {v y : Val}

def Updated (H : History c S p f a) (e : H.E) : Prop :=
  ∃ t : S.Thread, ∃ i v, t.1.val = 1 ∧ t.2.2.val = 480 ∧
    H.X.ev e = .own t (t,i) 0 (update c p v)

noncomputable def updates (H : History c S p f a) : Finset H.E :=
  (H.graph.finite_own (Q:=Updated H) (fun _ ⟨_,_,_,_,_,ev⟩ => ⟨_,_,_,_,ev⟩)).toFinset

theorem mem_updates : e ∈ updates H ↔ Updated H e := by simp [updates]

theorem earlier_update (he : H.X.ev e = .own t (t,i) 0 (update c p v))
    (hw : H.X.ev w = .own t (t,n) 0 (update c p y)) (lt : i < n) : H.X.co e w := by
  unfold update at he hw
  have po := H.po he hw (.inl lt)
  have cause := H.ok.po_acc_cause po he hw (by rw [proxy,he]) (by rw [proxy,hw])
    (by rw [address,address,he,hw]; rfl)
  have overlap : H.X.Overlap e w := by
    have h : Tile.words c p.ℓ .counter 0 ≠ [] := by simp [Tile.words,arrayBytes]
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨_,by rw [In,fp_own he]; exact List.mem_map_of_mem hl,
      by rw [In,fp_own hw]; exact List.mem_map_of_mem hl⟩
  exact H.ok.co_of_cause (by rw [Writes,acc?,he]; rfl) (by rw [Writes,acc?,hw]; rfl)
    overlap (H.ok.po_ne po) cause

theorem predict (ht : t.1.val = 1) (tid : t.2.2.val = 480)
    (ev : H.X.ev e = .own t (t,i) 0 (update c p v))
    (past : ∀ w ∈ updates H, H.X.co w e → ∃ j < c.tickets c.batch, H.X.rv w = .num j)
    (hj : j < c.tickets c.batch) (rv : H.X.rv e = .num j) :
    ∃ l < c.tickets c.batch, Answer H t.2.1.val l := by
  by_cases first : ∃ n y w, First H t n ∧ (H.runs t)[n]? = some ⟨[[update c p y]],[]⟩ ∧
      H.X.ev w = .own t (t,n) 0 (update c p y)
  · obtain ⟨n,y,w,least,hr,hw⟩ := first
    obtain ⟨l,hl,vl⟩ : ∃ l < c.tickets c.batch, H.X.rv w = .num l := by
      rcases lt_trichotomy n i with lt|rfl|lt
      · exact past w (mem_updates.mpr ⟨_,_,_,ht,tid,hw⟩) (earlier_update hw ev lt)
      · exact ⟨j,hj,by rwa [H.singleton hr hw ev]⟩
      exact (least i lt v e ev).elim
    refine ⟨l,hl,?_⟩
    intro u hu ux uid k hk r d hd ed
    obtain rfl := AllReduce.thread_ext (hu.trans ht.symm) ux (uid.trans tid.symm)
    obtain rfl : k = n := by
      rcases lt_trichotomy k n with lt|eq|lt
      · exact (least k lt _ _ ed).elim
      · exact eq
      exact (hk n lt _ _ hw).elim
    rw [← H.singleton hd ed hw] at vl
    exact (show H.X.rv d = r by rw [Exec.rv,acc?,ed]; rfl).symm.trans vl
  refine ⟨0,by omega,?_⟩
  intro u hu ux uid k hk r d hd ed
  obtain rfl := AllReduce.thread_ext (hu.trans ht.symm) ux (uid.trans tid.symm)
  exact (first ⟨_,_,_,hk,hd,ed⟩).elim

theorem increment_mark (P : Combine.Path H t (Tile.working c p f t b j) z 295)
    (ev : H.X.ev e = .own t (t,i) 0 (update c p v)) (le : i ≤ P.pre.length) :
    Marks P i (Tile.increment (Tile.words c p.ℓ .counter 0) j) ∧
    (H.runs t)[i]? = some ⟨[[update c p v]],[]⟩ := by
  obtain ⟨_,_,eq,h⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,hst,he⟩ := Option.bind_eq_some_iff.mp h
  have mem : update c p v ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hst,List.mem_of_getElem? he⟩
  obtain ⟨y,m,g,hy,shape⟩ := Prepare.mark P hr (by rintro rfl; simp at mem) le
  cases slot hy with
  | quiet h => exact (h.not_increment shape mem).elim
  | increment eq =>
    subst y
    obtain ⟨v',rfl⟩ := shape
    simp [update] at mem
    subst v'
    exact ⟨g,hr⟩
  | written eq => subst y; obtain rfl := shape; simp [update] at mem
  | full eq | empty eq => subst y; obtain ⟨_,rfl⟩ := shape; simp [update] at mem

variable (F : Frame H) (D : Domains H) (G : Setup H)
include F D G

theorem one_increment (ht : t.1.val = 1) (tid : t.2.2.val = 480)
    (ev : H.X.ev e = .own t (t,i) 0 (update c p v))
    (hw : H.X.ev w = .own t (t,n) 0 (update c p y))
    (hj : j < c.tickets c.batch) (answer : Answer H t.2.1.val j) : e = w := by
  have warp : t.2.2.val/32 = 15 := by omega
  obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket (active F D ht warp ev)
  obtain ⟨z,run⟩ := H.issued.1 t
  obtain ⟨P⟩ := segment (Tile.issued_live H ht warp hb lo hi hj) run
  have bound {d : H.E} {m k x} (h : H.X.ev d = .own t (t,m) k x) : m ≤ P.pre.length := by
    by_contra! lt
    exact post_of_later P h lt.le (finished F D G ht warp P hb lo hi hj answer
      (fun _ hr => H.visible_before h lt hr))
  obtain ⟨mark,hr⟩ := increment_mark P ev (bound ev)
  obtain ⟨next,_⟩ := increment_mark P hw (bound hw)
  obtain rfl : i = n := by
    rcases lt_trichotomy i n with lt|eq|lt
    · exact (Nat.lt_irrefl _ ((positions mark next (order ..)).mp lt)).elim
    · exact eq
    exact (Nat.lt_irrefl _ ((positions next mark (order ..)).mp lt)).elim
  exact H.singleton hr ev hw

theorem no_second (he : e ∈ updates H)
    (past : ∀ u ∈ updates H, H.X.co u e → ∃ j < c.tickets c.batch, H.X.rv u = .num j)
    (hj : j < c.tickets c.batch) (rv : H.X.rv e = .num j)
    (hw : w ∈ updates H) (co : H.X.co e w) : (H.X.ctaOf e).2 ≠ (H.X.ctaOf w).2 := by
  obtain ⟨t,i,v,ht,tid,ev⟩ := mem_updates.mp he
  obtain ⟨u,n,y,hu,uid,ew⟩ := mem_updates.mp hw
  intro same
  rw [ctaOf_own ev,ctaOf_own ew,H.cta_location,H.cta_location] at same
  obtain rfl := AllReduce.thread_ext (ht.trans hu.symm) same (tid.trans uid.symm)
  obtain ⟨l,hl,ans⟩ := predict ht tid ev past hj rv
  rw [one_increment F D G ht tid ev ew hl ans] at co
  exact H.ok.wf.co_irrefl _ co

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.no_second
