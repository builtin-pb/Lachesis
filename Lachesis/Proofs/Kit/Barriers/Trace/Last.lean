import Proofs.Kit.Barriers.Trace.Chart

/-!
# Locating a wait, including at the end of a restricted tape

For a participating sender, the projection locates its source
after the stalled acquire. No such source can be present, including
when that record exists in a speculative suffix of the thread's run.
Only a packet without this lane can need a separate rendezvous.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog

variable {Q Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
  {c : Crew Q} {mode : LocalWord → Mode} {code : EventList} {win : Nat → Nat}
  {T : List (Stamp LocalWord Nat)} {q : Stamp LocalWord Nat}
  {a i n m : Nat} {w : LocalWord} {t : Option Bool}

theorem Crew.Indexed.from_wait (D : c.Indexed win code mode T)
    (ha : a < c.roles) (hi : i < c.size a)
    (he : (code.flatMap (c.portion win a i))[m]? = some (.wait w t)) :
    ∃ x ∈ T, x.role = a ∧ x.word = w ∧ x.action = .wait t ∧ m = c.pos win code x i 0 := by
  obtain ⟨n,p,j,hp,hj,eq⟩ := offset.find he
  rw [← D.eq,List.getElem?_map] at hp
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hp
  have hr := c.role D.valid ha hi (i == win a)
  have hrole : x.role = a := by
    by_contra hn
    simp [portion,project,hr,hn] at hj
  subst a
  refine ⟨x,List.mem_of_getElem? hx,rfl,?_⟩
  cases hs : x.action with
  | send n v =>
    have mem := List.mem_of_getElem? hj
    simp [portion,project,hr,hs] at mem
  | wait u =>
    cases j with
    | zero =>
      simp [portion,project,hr,hs] at hj
      exact ⟨hj.1,by rw [hj.2],by rw [pos,D.cert.index hx,eq]⟩
    | succ => simp [portion,project,hr,hs] at hj

/-- Before relying on an election, test whether the packet can be
the last contribution. For a positive expectation we can instead
look for a completion by the same role. -/
def OneRole (code : EventList) (p : Packet LocalWord Nat) :=
  ∀ y ∈ code, y.word = p.word → ∀ n u, y.action = .send n u → y.role = p.role

def NeedsMeeting (code : EventList) (p : Packet LocalWord Nat) :=
  OneRole code p → ∀ n c tx, p.action = .send n (.mb c tx) → tx ≤ 0

private theorem finalSeat (u : Mode) {b : Nat} {d : Int}
    (h : u.upd (u.slots-1) = .mb b d) : d ≤ 0 := by
  cases u with
  | bar => contradiction
  | mb => cases h; exact le_rfl
  | transfer k size =>
    cases k <;> simp [Mode.upd,Mode.slots] at h <;> omega

namespace Chart

private theorem lastPost {f : Chart Th L E} {x : Stamp LocalWord Nat}
    (D : c.Indexed f.winner code mode T)
    (hx : x ∈ T) (prior : q.Prior x) (pos : 0 < x.width)
    (fill : ((f.layout c code G).plan mode T).Filled x.word x.phase) :
    ∃ y ∈ T, q.Prior y ∧ 0 < y.width ∧ NeedsMeeting code y.toPacket ∧ (f.layout c code G).Whole y := by
  by_cases solo : OneRole code x.toPacket
  · let j := (mode x.word).slots-1
    have xs := Stamp.covers.left pos
    have small := D.cert.bounds hx xs
    obtain ⟨a,y,hy,eq,hm,hj,send⟩ := fill j (by change j < (mode x.word).slots; unfold j; omega)
    have act := D.cert.update hy hj
    have role := solo _ (List.mem_of_getElem? (D.entry hy)) eq _ _ act
    have le := D.cert.order hx hy xs hj eq.symm hm.symm (by unfold j; omega)
    refine ⟨y,hy,⟨prior.waits,prior.role.trans role.symm,prior.before.trans_le le⟩,
      hj.positive,?_,Layout.whole D.cert hy (by rw [eq,hm]; exact fill)⟩
    intro _ n b d h
    have val := (Action.send.inj (act.symm.trans h)).2
    rw [eq] at val
    exact finalSeat _ val
  exact ⟨x,hx,prior,pos,fun one => (solo one).elim,Layout.whole D.cert hx fill⟩

variable {f : Chart Th L E} (H : f.Reads c code runs G)
  (D : c.Indexed f.winner code mode T)

include H D

theorem returned {b : E} (ha : a < c.roles) (hi : i < c.size a)
    (hm : (n,.wait w t) ∈ f.marks a i) (he : f.present G (f.thread a i) n b) :
    ((f.layout c code G).plan mode T).Wait w b := by
  obtain ⟨m,hit⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨x,hx,rfl,rfl,act,rfl⟩ := D.from_wait ha hi ((H.lane ha hi).get hit)
  exact ⟨_,x,hx,rfl,rfl,⟨t,act⟩,i,n,_,hi,hit,he⟩

theorem blocked (hq : q ∈ T) (hi : i < c.size q.role)
    (mark : (f.marks q.role i)[c.pos f.winner code q i 0]? = some (n,.wait q.word t))
    (cut : ∀ {m e}, Source G (f.thread q.role i) m e → n < m → False)
    (others : ∀ x ∈ T, q.Prior x → 0 < x.width → NeedsMeeting code x.toPacket →
      (c.localPulses x.toPacket (f.winner x.role) i).length = 0 → ¬(f.layout c code G).Whole x) :
    ∀ x ∈ T, q.Prior x → 0 < x.width → ¬((f.layout c code G).plan mode T).Filled x.word x.phase := by
  intro y hy pre positive fill
  obtain ⟨x,hx,prior,pos,needed,whole⟩ := lastPost D hy pre positive fill
  by_cases part : 0 < (c.localPulses x.toPacket (f.winner x.role) i).length
  · have hf := D.fits x hx
    obtain ⟨k,⟨hk,hit⟩,_⟩ := c.locate _ hf (H.winner _ (Crew.fits.role_lt _ _ hf))
      pos (prior.role ▸ hi) part
    obtain ⟨e,he⟩ := whole k hk
    obtain ⟨_,_,_,hit',hm,_,source⟩ := sent H D hx (D.cert.update hx hk) he
    rw [hit] at hit'
    cases hit'
    rw [← prior.role] at hm source
    have earlier := D.earlier (k := 0) hq (D.waiting hq hi prior.waits.choose_spec).2
      prior.role prior.before
    exact cut source (((seen H D hq hi).compare mark hm earlier).resolve_right (by simp))
  exact others _ hx prior pos needed (Nat.eq_zero_of_not_pos part) whole

end Chart

end Lachesis.Flow.Barriers

/-!
## Supply up to a local wait

The local bound is an offset in the lane's list of marks. All
contributors from one role are present up to the last such offset.
-/

namespace Lachesis.Flow.Barriers.Chart

open Exec.Protocol Prog

variable {Q Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]

section

def Posted (f : Chart Th L E) (r i upto : Nat) : Prop :=
  upto ≤ (f.marks r i).length ∧ ∀ {k n w u}, k < upto →
    (f.marks r i)[k]? = some (n,.post w u) → ∃ a, f.post (f.thread r i) n = some a

variable {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
  {f : Chart Th L E} {c : Crew Q} {code : EventList}
  {T : List (Stamp LocalWord Nat)} {mode : LocalWord → Mode} {x : Stamp LocalWord Nat}

theorem provided (R : f.Reads c code runs G) (I : c.Indexed f.winner code mode T)
    (hx : x ∈ T)
    (done : ∀ i, i < c.size x.role → ∃ j, x.rank < j ∧
      f.Posted x.role i (offset code (c.portion f.winner x.role i) j)) :
    (f.layout c code G).Whole x := by
  intro k hk
  have fit := I.fits _ hx
  have hr := Crew.fits.role_lt _ _ fit
  obtain ⟨i,j,hl⟩ := c.total _ fit (R.winner _ hr) hk
  obtain ⟨hi,hj⟩ := c.local_hit _ hl
  have get := I.sending hx hi (I.cert.update hx hk) hj
  obtain ⟨u,lt,hp⟩ := done i hi
  have pos : c.pos f.winner code x i j < offset code (c.portion f.winner x.role i) u :=
    offset.lt (I.entry hx) hj lt
  have bound := pos.trans_le hp.1
  have hit := List.getElem?_eq_getElem bound
  generalize (f.marks x.role i)[c.pos f.winner code x i j] = y at hit
  obtain ⟨n,p⟩ := y
  obtain rfl := Option.some.inj (((seen R I hx hi).get hit).symm.trans get)
  obtain ⟨a,ha⟩ := hp.2 pos hit
  exact ⟨a,by simp [layout,hl,hit,ha]⟩

end

/-!
## Delivery inside a counted barrier

The ticket of a named wait identifies the previous packet from
that role. Each member contributed. Recover any member's actual
release, even when the member issued no further record.
-/

section

variable {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
  {c : Crew Q} {code : EventList} {T : List (Stamp LocalWord Nat)} {mode : LocalWord → Mode}
  {f : Chart Th L E} {r i j n : Nat} {w : LocalWord} {b : E}

theorem peerPost (R : f.Reads c code runs G) (I : c.Indexed f.winner code mode T)
    (rules : ((f.layout c code G).plan mode T).Rules G) (ha : G.Admitted)
    (hr : r < c.roles) (hi : i < c.size r) (hj : j < c.size r)
    (wait : (n,.wait w none) ∈ f.marks r i)
    (actual : f.present G (f.thread r i) n b) :
    ∃ m u a, (m,.post w u) ∈ f.marks r j ∧ f.post (f.thread r j) m = some a ∧
      G.Obs a b ∧ G.Sync a b ∧ G.tcgen05 a = false := by
  obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp wait
  obtain ⟨q,hq,rfl,rfl,act,rfl⟩ := I.from_wait hr hi ((R.lane hr hi).get hp)
  obtain ⟨x,prev,phase⟩ := I.cert.named hq act
  obtain ⟨l,hl,_⟩ := I.named hq hj act prev
  have hf := I.fits _ prev.member
  obtain ⟨k,⟨seat,found⟩,_⟩ := c.locate _ hf (R.winner _ (Crew.fits.role_lt _ _ hf))
    prev.nonempty (prev.role.symm ▸ hj) hl
  obtain ⟨a,sent,_,seen,sync,plain,-⟩ := Layout.delivered I.cert rules ha prev.member seat prev.word
    (show x.phase < q.phase by omega) ⟨q,hq,rfl,rfl,⟨none,act⟩,i,n,_,hi,hp,actual⟩
  simp only [layout,found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at sent
  obtain ⟨⟨m,pulse⟩,mark,post⟩ := sent
  have action := I.cert.update prev.member seat
  have test := I.sending prev.member (prev.role.symm ▸ hj) action hl
  obtain rfl := Option.some.inj (((Chart.seen R I prev.member (prev.role.symm ▸ hj)).get mark).symm.trans test)
  rw [prev.role,prev.word] at mark
  rw [prev.role] at post
  exact ⟨_,_,_,List.mem_of_getElem? mark,post,seen,sync,plain⟩

end

end Lachesis.Flow.Barriers.Chart
