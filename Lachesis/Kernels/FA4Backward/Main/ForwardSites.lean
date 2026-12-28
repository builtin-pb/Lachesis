import Kernels.FA4Backward.Main.ForwardFoot
import Kernels.FA4Backward.Main.ForwardIndex

/-! # Actual allocator sites in the done prefix

An access to the allocator identifies a successful instruction.
Its issuing warp and ordinal then follow from the offer PC. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Warp Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {c i j k m pc n : Nat} {a : Act} {r : Record}
  {l : Place} {o : Offer} {ins : Offers} {x : Alloc.Tag} {e : H.E}
  {z : Lachesis.Access Place Empty .thread}

theorem checked (sh : shape t a m r) (met : MeetR r l o ins) :
    ∃ p, point a = some p ∧ Named.line p = o.site := by
  cases a with
  | handle =>
    obtain ⟨_,rfl⟩ := sh
    obtain ⟨st,hs,he⟩ := met.mem
    obtain rfl := List.mem_singleton.mp hs
    simp at he
  | localStep => exact (sh.2 _ _ _ met).elim
  | broadcast =>
    obtain ⟨_,rfl⟩ := sh
    rw [(Slots.offer met).2.1]
    exact ⟨_,rfl,rfl⟩
  | check =>
    rw [(Checks.offer sh.2 met).2]
    exact ⟨_,rfl,rfl⟩

private theorem line {p : Point} (eq : Named.line p = o.site)
    (pc : o.site ∈ codes) : ordinaryPC p = false := by
  rw [← eq] at pc
  cases p <;> simp [Named.line,codes,ordinaryPC] at pc ⊢ <;> omega

private theorem touch {tail : List (List (Ev Place))} {u : Told} {test : Bool}
    (clean : Simple tail)
    (h : ((sync t m pc n false u tail test).own[k]?).bind (·[j]?) = some (.acc z))
    (hit : Alloc.word c ∈ z.fp) :
    (sync t m pc n false u tail test).fails = false ∧
      ∃ st ∈ tail, Ev.acc z ∈ st := by
  obtain ⟨st,hs,hb⟩ := Option.bind_eq_some_iff.mp h
  have mem := List.mem_of_getElem? hs
  have got := List.mem_of_getElem? hb
  unfold sync at mem
  dsimp only at mem
  split at mem
  · next ok =>
    refine ⟨(sync_pass clean).mpr ok,?_⟩
    rcases List.mem_append.mp mem with mem|mem
    · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> simp [meetEv] at got
      all_goals subst z; simp [Alloc.word,shuffle_slot] at hit
    exact ⟨st,mem,got⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> simp [meetEv] at got

private theorem grant (sh : shape t (.alloc t) m r)
    (atJ : (r.own[k]?).bind (·[j]?) = some (.acc z))
    (hit : Alloc.word c ∈ z.fp) :
    block t - block t%2 = c-c%2 ∧ block t%2 = 0 ∧ r.fails = false := by
  obtain ⟨⟨u,p,_,rfl⟩,_⟩ := sh
  obtain ⟨pass,st,hs,hz⟩ := touch (Alloc.grant_clean _ _ _ _) atJ hit
  by_contra bad
  have word : Alloc.word c ≠ Alloc.word (block t) ∨ block t%2 = 1 := by
    by_cases eq : Alloc.word c = Alloc.word (block t)
    · have same := (Loc.alloc.inj (Prod.mk.inj eq).2).1
      exact .inr (by by_contra ne; exact bad ⟨same.symm,by omega,pass⟩)
    exact .inl eq
  have safe : ∀ s ∈ Alloc.grant t m u p, ∀ y ∈ s, Alloc.word c ∉ y.fp := by
    unfold Alloc.grant
    dsimp only
    split_ifs <;> simp [Ev.fp,Alloc.word,Alloc.hand,Alloc.mem_cells,shuffle_slot,
      mem_sharedBytes,FA4Causal.sm] <;> simp [Alloc.word] at word <;> omega
  exact safe _ hs _ hz hit

private theorem stop (sh : shape t (.relinquish t) m r)
    (atJ : (r.own[k]?).bind (·[j]?) = some (.acc z))
    (hit : Alloc.word c ∈ z.fp) :
    block t - block t%2 = c-c%2 ∧ r.fails = false := by
  obtain ⟨⟨u,p,_,rfl⟩,_⟩ := sh
  obtain ⟨pass,st,hs,hz⟩ := touch (Alloc.giveUp_clean _ _ _ _) atJ hit
  refine ⟨?_,pass⟩
  by_contra neq
  have safe : ∀ s ∈ Alloc.giveUp t m u p, ∀ y ∈ s, Alloc.word c ∉ y.fp := by
    unfold Alloc.giveUp
    dsimp only
    split_ifs <;> simp [Ev.fp,Alloc.word,Ne.symm neq]
  exact safe _ hs _ hz hit

private theorem give (sh : shape t (.dealloc t) m r)
    (atJ : (r.own[k]?).bind (·[j]?) = some (.acc z))
    (hit : Alloc.word c ∈ z.fp) :
    block t - block t%2 = c-c%2 ∧ r.fails = false := by
  obtain ⟨⟨u,p,_,rfl⟩,_⟩ := sh
  obtain ⟨pass,st,hs,hz⟩ := touch (Alloc.free_clean _ _ _ _) atJ hit
  refine ⟨?_,pass⟩
  by_contra neq
  have safe : ∀ s ∈ Alloc.free t m u p, ∀ y ∈ s, Alloc.word c ∉ y.fp := by
    unfold Alloc.free
    dsimp only
    split_ifs <;> simp [Ev.fp,Alloc.word,Alloc.mem_cells,Ne.symm neq]
  exact safe _ hs _ hz hit

theorem visits
    (emb : ∀ ⦃t⦄, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (hi : ¬ H.X.IsInit e) (hl : H.X.In e (Alloc.word c)) :
    ∃ t : S.Thread, ∃ i k y x, H.X.ev e = .own t (t,i) k y ∧ Alloc.Site H c t i x := by
  obtain ⟨t,ht,i,k,j,z,r,he,hr,atJ,hit,l,o,ins,met,hp⟩ := access D hl hi
  rcases (emb ht).observed hr ⟨_,_,_,he⟩ with quiet|⟨d,a,m,ha,rfl,sh⟩
  · exact (quiet.noMeet met).elim
  obtain ⟨p,pt,eq⟩ := checked sh.1 met
  obtain ⟨hw,⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩ := identify ha pt (line eq hp)
  · obtain ⟨home,side,ok⟩ := grant sh.1 atJ hit
    exact ⟨t,_,k,_,.take,he,ht.launch,home,side,hw,m,r,hr,sh.1,ok⟩
  · obtain ⟨home,ok⟩ := stop sh.1 atJ hit
    exact ⟨t,_,k,_,.stop ⟨block t%2,by omega⟩,he,ht.launch,home,rfl,hw,m,r,hr,sh.1,ok⟩
  obtain ⟨home,ok⟩ := give sh.1 atJ hit
  exact ⟨t,_,k,_,.give ⟨block t%2,by omega⟩,he,ht.launch,home,rfl,hw,m,r,hr,sh.1,ok⟩


def atTag (D : Setup S) (t : S.Thread) : Alloc.Tag → Nat
  | .take => atTake D t
  | .stop _ => atStop D t
  | .give _ => atFree D t

private theorem positioned
    (emb : (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (pe : H.Present t i) (hr : (H.runs t)[i]? = some r)
    (sh : shape t (x.action t) m r) :
    warp t = 12 ∧ i = pos t (atTag D t x) := by
  have pointX : ∃ p, point (x.action t) = some p := by cases x <;> exact ⟨_,rfl⟩
  obtain ⟨p,hp⟩ := pointX
  obtain ⟨o,ins,met⟩ := Named.point_head sh hp
  obtain ⟨y,hy,eq⟩ := checked sh met
  have pc : o.site ∈ codes := by
    rw [← eq]
    cases x <;> cases hy <;> simp [Named.line,codes]
  rcases emb.observed hr pe with quiet|⟨d,a,n,ha,rfl,s⟩
  · exact (quiet.noMeet met).elim
  obtain ⟨w,hw,eq'⟩ := checked s.1 met
  obtain ⟨hw',casesD⟩ := identify ha hw (line eq' pc)
  refine ⟨hw',congrArg _ ?_⟩
  have same := eq'.trans eq.symm
  clear hp sh
  rcases casesD with ⟨rfl,_,pw⟩|⟨rfl,_,pw⟩|⟨rfl,_,pw⟩
  all_goals cases x <;> cases hy <;> first | rfl | cases pw.symm.trans same


theorem grant_position
    (emb : (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (pe : H.Present t i) (g : Handle.Grant H t i) :
    warp t = 12 ∧ i = pos t (atTake D t) := by
  obtain ⟨m,r,hr,sh,_⟩ := g
  exact positioned (x:=.take) emb pe hr sh

theorem site_position
    (emb : (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (pe : H.Present t i) (s : Alloc.Site H c t i x) :
    i = pos t (atTag D t x) := by
  obtain ⟨m,r,hr,sh,_⟩ := s.record
  exact (positioned emb pe hr sh).2

theorem events (D : Setup S) (ok : H.Sound) (c : Nat) : Alloc.Events H c := by
  obtain ⟨pos,emb,_⟩ := Cluster.rounds D ok
  refine ⟨fun _ hi _ hl => visits (D:=D) (pos:=pos) (fun _ => emb _) hi hl,?_,?_⟩
  · intro t i j x u v pu pv
    have em := emb t ⟨u.launch⟩
    exact (site_position (pos:=pos) em pu u).trans (site_position (pos:=pos) em pv v).symm
  intro t i x site pe _ neq
  have em := emb t ⟨site.launch⟩
  have lt : pos t (atTake D t) < i := by
    rw [site_position (pos:=pos) em pe site]
    apply em.mono
    cases x <;> simp only [atTag,atFree,atStop] <;> first | contradiction | omega

  obtain ⟨r,m,hr,sh,reply⟩ := em.prior pe lt (take_at D site.role)
  exact ⟨_,lt,m,r,hr,sh.1,reply _ rfl⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.events
