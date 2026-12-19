import Proofs.Kit.Barriers.Wait.Peers
import Proofs.Kit.Shape

/-!
# A contribution from a subset of a role

When every lane contributes, the waiting lane is itself missing.
Otherwise an intervening rendezvous or another proved dependency
must keep a send after a stalled parity wait out of the restriction.
This obligation concerns actual records and the packet shape, without
a need for the kernel to state absolute phases or seat assignments.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog

section

variable {Q Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
  {D : E → Prop} {H : Exec (ids Th Cta Clu L) {e // D e}}
  {c : Crew Q} {code : EventList} {T : List (Stamp LocalWord Nat)} {mode : LocalWord → Mode}
  {q : Stamp LocalWord Nat} {i j n m : Nat} {b : E}

def Held (G : Exec (ids Th Cta Clu L) E) (H : Exec (ids Th Cta Clu L) {e // D e})
    (c : Crew Q) (code : EventList) (win : Nat → Nat) (atWord : LocalWord → List L)
    (r i : Nat) (b : E) (t : Th) (m : Nat) :=
  ∀ bit, Acquire G b (.parity bit) →
    ∀ p ∈ code, p.role = r → NeedsMeeting code p → (c.localPulses p (win r) i).length = 0 →
    ∀ n u, 0 < n → p.action = .send n u →
      ∀ k e, m < k → Chart.Source H t k e → H.fp e = atWord p.word → Update H e u → False

namespace Chart

variable (f : Chart Th L {e // D e}) (c : Crew Q) (code : EventList)

def Candidate (G : Exec (ids Th Cta Clu L) E) (H : Exec (ids Th Cta Clu L) {e // D e})
    (mode : LocalWord → Mode) (T : List (Stamp LocalWord Nat)) (q : Stamp LocalWord Nat) :=
  ∃ b i n t, G.WaitsAt D b ∧ f.Stopped c code G T b q i n t ∧
    ((mode q.word).named = false → ∀ x ∈ T, q.Prior x → 0 < x.width → NeedsMeeting code x.toPacket →
      (c.localPulses x.toPacket (f.winner x.role) i).length = 0 → ¬(f.layout c code H).Whole x)

variable {f c code} {atWord : LocalWord → List L} {u : Option Bool}

theorem eligible (R : f.Reads c code runs H) (I : c.Indexed f.winner code mode T)
    (place : ∀ {w e}, ((f.layout c code H).plan mode T).Arr w e → H.fp e = atWord w)
    (hb : G.WaitsAt D b) (pause : f.Stopped c code G T b q i n u)
    (other : ∀ j, j < c.size q.role → ∃ a m v, f.Stopped c code G T a q j m v ∧
      Held G H c code f.winner atWord q.role i b (f.thread q.role j) m) :
    f.Candidate c code G H mode T q := by
  refine ⟨b,i,n,u,hb,pause,?_⟩
  intro ordinary x hx prior pos needed absent whole
  have htest := I.cert.test pause.mem pause.act
  simp only [ordinary,Bool.false_eq_true,ite_false] at htest
  subst u
  have acq := pause.hit.acquired ((R.waits (List.mem_of_getElem? pause.mark)).2 _ rfl)
  have covered : x.covers x.start := ⟨le_rfl,by omega⟩
  obtain ⟨e,send⟩ := whole _ covered
  have act := I.cert.update hx covered
  obtain ⟨j,l,k,hl,mark,update,src⟩ := sent R I hx act send
  have hj := (c.local_hit _ hl).1
  rw [← prior.role] at hj mark src absent
  obtain ⟨a,m,v,peer,held⟩ := other j hj
  have lt := I.earlier (k := l) pause.mem (I.waiting pause.mem hj peer.act).2 prior.role prior.before
  have earlier := ((seen R I pause.mem hj).compare peer.mark mark lt).resolve_right (by simp)
  exact held _ acq x.toPacket (List.mem_of_getElem? (I.entry hx)) prior.role.symm needed absent _ _ pos act
    k e earlier src (place ⟨_,_,x,hx,rfl,rfl,covered,send⟩) update

end Chart

end

/-!
## From a local result to all earlier posts

The warp progress proof supplies its earliest outstanding phase
wait, with corresponding phase records on every lane. No such record
has outstanding predecessors. The lane comparison only concerns
phase observations, with no information about asynchronous effects.
-/

section

variable {Q Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {D : E → Prop} {H : Exec (ids Th Cta Clu L) {e // D e}}
  {f : Report Th L} {name : E → Name Th L}
  {th : Nat → Nat → Th} {win : Nat → Nat} {c : Crew Q} {code : EventList}
  {r i j n m : Nat} {b : E}
  {T : List (Stamp LocalWord Nat)} {mode : LocalWord → Mode}
  {q : Stamp LocalWord Nat} {atWord : LocalWord → List L}

def First (G : Exec (ids Th Cta Clu L) E) (H : Exec (ids Th Cta Clu L) {e // D e})
    (th : Nat → Nat → Th) (c : Crew Q) (code : EventList) (win : Nat → Nat)
    (atWord : LocalWord → List L) (r : Nat) :=
  ∃ i n b, i < c.size r ∧ G.WaitsAt D b ∧ AtPhase G (th r i) n b ∧
    ∀ j, j < c.size r → ∃ m a, AtPhase G (th r j) m a ∧
      (∀ e, G.po e a → D e) ∧ Held G H c code win atWord r i b (th r j) m ∧
      ∃ S, Matches G (th r i) (th r j) S ∧ Matches G (th r j) (th r i) (flip S) ∧ S n m

/-- The stop is at the end, or includes the first pending event. -/
def Ends (G : Exec (ids Th Cta Clu L) E) (D : E → Prop) (runs : Th → List (StepOut L)) (limit : Th → Nat) :=
  ∀ t, limit t = (runs t).length ∨
    ∃ b m k y, G.ev b = .own t (t,m) k y ∧ G.WaitsAt D b ∧ limit t = m+1

theorem Ends.before {limit : Th → Nat} {t} (h : Ends G D runs limit) (he : P.Executes runs G)
    (ev : AtPhase G t n b) (done : ∀ a, G.po a b → D a) : n < limit t := by
  obtain ⟨_,_,_,_,_,atB,_⟩ := ev
  rcases h t with eq | ⟨a,m,k,y,atA,ha,eq⟩
  · rw [eq]; exact he.upTo.own_lt atB
  rw [eq]
  exact Nat.lt_succ_of_le (le_of_not_gt fun lt =>
    ha.1 (done a (he.upTo.order atA atB (.inl lt))))

theorem Ends.quiet {limit : Th → Nat} (h : Ends G D runs limit) (t)
    (done : ∀ e, G.thOf e = some t → D e) : limit t = (runs t).length := by
  rcases h t with eq | ⟨a,m,k,y,atA,ha,_⟩
  · exact eq
  exact (ha.1 (done a (by simp [Exec.thOf,atA]))).elim

theorem Report.first (he : P.Executes runs G) (hang : G.HangAt D) (hp : G.RestrictsTo D H)
    (inj : Function.Injective name)
    (hc : ∀ x, (P.evAt runs x).isSome → ∃ a, name a = x)
    (hn : ∀ a, P.evAt runs (name a) = some ((G.ev a).mapE name))
    (hf : f.Valid runs (name ∘ Subtype.val) H) (ends : Ends G D runs f.limit)
    (obs : (f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) th win).Reads c code runs H)
    (I : c.Indexed win code mode T) (hr : r < c.roles)
    (place : let a := f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) th win
      ∀ {w e}, ((a.layout c code H).plan mode T).Arr w e → H.fp e = atWord w)
    (first : First G H th c code win atWord r) :
    let a := f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) th win
    ∃ q, q.role = r ∧ a.Candidate c code G H mode T q ∧ a.Through c code r q.rank := by
  intro chart
  obtain ⟨i,n,b,hi,hb,ev,peers⟩ := first
  have inside := ends.before he ev hb.2.2
  obtain ⟨x,u,rfl,hx⟩ := atPhase hn hf obs I hr hi ev inside
  have each (j) (hj : j < c.size x.role) :
      ∃ a m v, chart.Stopped c code G T a x j m v ∧ (∀ e, G.po e a → D e) ∧
        Held G H c code win atWord x.role i b (th x.role j) m := by
    obtain ⟨m,a,atA,pre,held,S,prev,back,related⟩ := peers j hj
    obtain ⟨v,hy⟩ := sameWait he hn hf obs I hr hi hj prev back atA inside (ends.before he atA pre) related
      (q := x) ⟨hx.mem,rfl,hi,u,hx.act,hx.mark⟩
    exact ⟨a,m,v,hy,pre,held⟩
  refine ⟨x,rfl,Chart.eligible obs I place hb hx ?_,?_⟩
  · intro j hj
    obtain ⟨a,m,v,hy,_,held⟩ := each j hj
    exact ⟨a,m,v,hy,held⟩
  intro j hj
  obtain ⟨a,m,v,hy,pre,_⟩ := each j hj
  exact preceding he hang hp inj hc hn hf (fun _ _ h => h) pre
    (Chart.seen obs I hx.mem hj) hy.mark hy.hit

end

end Lachesis.Flow.Barriers
