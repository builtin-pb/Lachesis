import Kernels.FA4Backward.Main.AllocProtect
import Kernels.FA4Backward.Main.AllocProtectStart

/-! # From warp 12's records to the allocator proof

The script identifies the instruction and issuer of each access to
the allocator. Derive all operations on that word, including the
optional waits of non-leaders. A deallocation at stage two also
touches the cells, at a different event of the stage.
-/

namespace Lachesis.Backward.Main.Alloc
open Front Setup Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {H : History S} {t : S.Thread}
  {c i j k : Nat} {x : Tag} {a b : H.E}

def Tag.rank : Tag → Fin 2
  | .take => 0
  | .stop q | .give q => q

def Tag.action (t : S.Thread) : Tag → Act
  | .take => .alloc t
  | .stop _ => .relinquish t
  | .give _ => .dealloc t

structure Site (H : History S) (c : Nat) (t : S.Thread) (i : Nat) (x : Tag) : Prop where
  launch : t.1.val = 1
  cluster : block t - block t%2 = c-c%2
  side : block t%2 = x.rank.val
  role : warp t = 12
  record : ∃ m r, (H.runs t)[i]? = some r ∧ shape t (x.action t) m r ∧ r.fails = false

structure Events (H : History S) (c : Nat) : Prop where
  visit : ∀ a, ¬H.X.IsInit a → H.X.IsMemOp a → H.X.In a (word c) →
    ∃ t : S.Thread, ∃ i k y x, H.X.ev a = .own t (t,i) k y ∧ Site H c t i x
  once : ∀ ⦃t i j x⦄, Site H c t i x → Site H c t j x →
    H.Present t i → H.Present t j → i = j
  prior : ∀ ⦃t i x⦄, Site H c t i x → H.Present t i → lane t = 0 → x ≠ .take →
    ∃ j < i, Handle.Grant H t j

private theorem Site.word_eq (s : Site H c t i x) : word (block t) = word c := by
  rw [word,s.cluster]; rfl

private theorem Site.tid_eq (s : Site H c t i x) (lead : lane t = 0) : tid t = 384 := by
  have hw : tid t / 32 = 12 := s.role
  change tid t % 32 = 0 at lead
  omega

private theorem classify (s : Site H c t i x) {y} (he : H.X.ev a = .own t (t,i) k y)
    (hy : ownAt H.runs t i k j = some y) (hl : H.X.In a (word c)) :
    (Changed H c a x ∧ k = 2 ∧ j = 0 ∧ lane t = 0) ∨ Checked H c a := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (word c) := by
    unfold word; infer_instance
  rw [In,fp_own he] at hl
  have raw := lone.mem.mp hl
  have eq := s.word_eq
  have side := s.side
  obtain ⟨m,r,hr,h,ok⟩ := s.record
  have noStore : word c ∉ sharedBytes (block t) 288 4 := by
    simp [mem_sharedBytes,word,FA4Causal.sm]
  cases x with
  | take =>
    change block t%2 = 0 at side
    obtain ⟨u,p,legal,rr⟩ := passed (grant_clean t m) h ok
    by_cases lead : lane t = 0
    · rw [permit,ite_eq_left ⟨lead,side⟩,decide_eq_true_eq] at legal
      by_cases tail : p.num 1 = 0
      all_goals
        rcases k with _|_|_|_|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
          simp [ownAt,hr,rr,grant,syncEvs,meetEv,lead,side,tail] at hy
      all_goals subst y
      all_goals try (simp [Ev.fp,hand,word,mem_cells,Script.shuffle_slot] at raw; done)
      all_goals try exact (noStore raw).elim
      all_goals
        rw [eq] at he
        exact .inl ⟨⟨t,i,p.num 0,u.own 2,he,fun _ => legal.1⟩,rfl,rfl,lead⟩
    rcases k with _|_|_|k <;> rcases j with _|_|j <;>
      simp [ownAt,hr,rr,grant,syncEvs,meetEv,lead] at hy
    all_goals subst y; simp [Ev.fp,word,Script.shuffle_slot] at raw
  | stop q =>
    change block t%2 = q.val at side
    obtain ⟨u,p,_,rr⟩ := passed (giveUp_clean t m) h ok
    by_cases lead : lane t = 0 <;> by_cases tail : p.num 0 = 0
    all_goals
      rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
        simp [ownAt,hr,rr,giveUp,syncEvs,meetEv,lead,side,bne_iff_ne,tail] at hy
    all_goals subst y
    all_goals try (simp [Ev.fp,word,Script.shuffle_slot] at raw; done)
    all_goals
      rw [eq] at he
      first
      | exact .inl ⟨⟨t,i,0,u.own 2,he,nofun⟩,rfl,rfl,lead⟩
      | exact .inr ⟨t,i,_,_,_,he,rfl⟩
  | give q =>
    change block t%2 = q.val at side
    obtain ⟨u,p,_,rr⟩ := passed (free_clean t m) h ok
    by_cases lead : lane t = 0 <;> by_cases tail : p.num 0 = 0
    all_goals
      rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
        simp [ownAt,hr,rr,free,syncEvs,meetEv,lead,side,bne_iff_ne,tail] at hy
    all_goals subst y
    all_goals try (simp [Ev.fp,word,mem_cells,Script.shuffle_slot] at raw; done)
    all_goals
      rw [eq] at he
      first
      | exact .inl ⟨⟨t,i,0,u.own 2,he,nofun⟩,rfl,rfl,lead⟩
      | exact .inr ⟨t,i,_,_,_,he,rfl⟩

private theorem name {name : H.E → Name S.Thread Place}
    (ev : Events H c)
    (valid : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (ha : Changed H c a x) :
    ∃ t : S.Thread, ∃ i y, Site H c t i x ∧ lane t = 0 ∧
      name a = .own t i 2 0 ∧ H.X.ev a = .own t (t,i) 2 y := by
  obtain ⟨t,i,k,y,z,he,s⟩ := ev.visit a ha.info.2.2.1 (.inl ha.info.1) ha.hit
  obtain ⟨n,j,eq,nm,hy⟩ := Prog.own_name valid he
  have ni : n = i := congrArg Prod.snd eq.symm
  subst n
  rcases classify s he hy ha.hit with ⟨hz,rfl,rfl,lead⟩|⟨_,_,_,_,_,read,_⟩
  · obtain rfl := ha.tag hz
    exact ⟨_,_,_,s,lead,nm,he⟩
  have hw := ha.info.2.1
  simp [Writes,acc?,read,Op.writes] at hw

theorem Events.home (ev : Events H c) (ha : Changed H c a .take) :
    H.X.IsThread a ∧ H.X.ctaOf a = (1,c-c%2) := by
  obtain ⟨_,_,_,valid,_,ct,_⟩ := H.graph
  obtain ⟨t,i,y,s,_,_,he⟩ := name ev valid ha
  refine ⟨⟨_,_,_,_,he⟩,?_⟩
  have side : block t%2 = 0 := s.side
  have leader : block t = c-c%2 := by simpa [side] using s.cluster
  rw [ctaOf_own he,ct]
  exact Prod.ext s.launch leader

theorem Events.updates (ev : Events H c) (D : Setup S) (g : Handle.Census H) :
    Updates H c where
  accesses a ni mem hit := by
    obtain ⟨t,i,k,y,x,he,s⟩ := ev.visit a ni mem hit
    obtain ⟨n,j,eq,hy⟩ := H.own he
    have ni : n = i := congrArg Prod.snd eq.symm
    subst n
    exact (classify s he hy hit).imp_left (fun h => ⟨x,h.1⟩)
  once := by
    intro a b x ha hb
    obtain ⟨f,inj,_,valid,_⟩ := H.graph
    obtain ⟨t,i,_,s,lead,nm,he⟩ := name ev valid ha
    obtain ⟨u,j,_,s',lead',nm',he'⟩ := name ev valid hb
    have ct : block t = block u := by
      have := s.cluster.trans s'.cluster.symm
      have := s.side.trans s'.side.symm
      omega
    obtain rfl := Setup.thread_ext (s.launch.trans s'.launch.symm) ct
      ((s.tid_eq lead).trans (s'.tid_eq lead').symm)
    obtain rfl := ev.once s s' ⟨_,_,_,he⟩ ⟨_,_,_,he'⟩
    exact inj (nm.trans nm'.symm)
  start := by
    intro a x ha ne
    obtain ⟨_,_,_,valid,_⟩ := H.graph
    obtain ⟨t,i,_,s,lead,_,he⟩ := name ev valid ha
    obtain ⟨j,lt,site⟩ := ev.prior s ⟨_,_,_,he⟩ lead ne
    obtain ⟨z,hz,lt'⟩ := grant_before g D site lead lt he ha.info.2.1 ha.info.1
    obtain ⟨u,p,b,v,hu,hv⟩ := hz
    rw [s.word_eq] at hu
    exact ⟨z,⟨u,p,b,v,hu,hv⟩,lt'⟩

theorem Site.free_event {q : Fin 2} (s : Site H c t i (.give q)) (lead : lane t = 0)
    (hc : H.Covered t i) : ∃ a, Changed H c a (.give q) := by
  obtain ⟨m,r,hr,h,ok⟩ := s.record
  obtain ⟨u,p,_,rr⟩ := passed (free_clean t m) h ok
  have side : block t%2 = q.val := s.side
  obtain ⟨a,he⟩ := hc (k:=2) (j:=0)
    (y:=.acc ⟨[word c],.rmw .weak (.dealloc q.val 0 16) none (u.own 2)⟩)
    (by rw [ownAt,hr,rr]; simp only [free,lead,↓reduceIte,side,s.word_eq]; rfl)
  exact ⟨a,t,i,0,u.own 2,he,nofun⟩

theorem Events.protect (ev : Events H c) (D : Setup S) (g : Handle.Census H) {done : Prop}
    (complete : done → ∀ ⦃t i x⦄, Site H c t i x → H.Present t i → lane t = 0 →
      ∀ q, ∃ s : S.Thread, ∃ j, Site H c s j (.give q) ∧ lane s = 0 ∧ H.Covered s j) :
    H.X.Protected (word c) done := by
  apply (ev.updates D g).protect D
  intro hd a x ha q
  obtain ⟨_,_,_,valid,_⟩ := H.graph
  obtain ⟨_,_,_,site,lead,_,he⟩ := name ev valid ha
  obtain ⟨_,_,s,lead',hc⟩ := complete hd site ⟨_,_,_,he⟩ lead q
  exact s.free_event lead' hc

end Lachesis.Backward.Main.Alloc

#print axioms Lachesis.Backward.Main.Alloc.Events.protect
