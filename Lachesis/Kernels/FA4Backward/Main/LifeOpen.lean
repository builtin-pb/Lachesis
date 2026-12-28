import Kernels.FA4Backward.Main.ForwardFinish
import Kernels.FA4Backward.Main.PortProtect
import Kernels.FA4Backward.Bounded

/-! # The first half of every peer lifetime

The last common cluster wait needs an actual counted event on the
other CTA. That wait precedes every later issue, and an issue
precedes each of its units, including a completion signal. -/

namespace Lachesis.Backward.Main.Life
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}


theorem cta (h : Active D t) (ev : H.X.ev e = .own t (t,i) k x) :
    H.X.ctaOf e = (1,block t) := by
  obtain ⟨_,_,_,_,_,ct,_⟩ := H.graph
  rw [ctaOf_own ev,ct]
  exact Prod.ext h.launch rfl

theorem origin (h : Active D t) (src : AtIssue H t i e) :
    H.X.originCta e = (1,block t) := by
  obtain ⟨o,k,x,ev,rfl|issue⟩ := src
  · have := cta h ev
    rw [originCta,ev]; exact this
  cases he : H.X.ev e <;> simp [issueOf,he] at issue
  subst_vars
  rw [originCta,he]
  exact cta h ev

theorem home_shared (H : History S) : H.X.home (some 1,sm c p) = (1,c) := by
  obtain ⟨_,_,_,_,_,_,_,_,hm,_⟩ := H.graph
  rw [hm,sm_eq]; rfl

theorem home_cell (H : History S) : H.X.home (some 1,.cell c r p) = (1,c) := by
  obtain ⟨_,_,_,_,_,_,_,_,hm,_⟩ := H.graph
  rw [hm]; rfl

theorem peer (h : Active D t) (same : c-c%2 = block t-block t%2)
    (hi : i < 512) :
    ∃ u : S.Thread, Active D u ∧ block u = c ∧ tid u = i := by
  obtain ⟨u,⟨ht,base,rank,htid⟩,_⟩ :=
    D.rank_thread (t:=t) h.launch (r:=c%2) (by omega) hi
  rw [D.main t h.launch,(D.main_even _).1,(D.main_even _).1] at base
  rw [D.main t h.launch,D.main_rank] at rank
  exact ⟨u,⟨ht⟩,by omega,htid⟩

variable
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (prot : (plan D H pos).Protocol Word.mode H.X)

include emb rounds in
theorem opened (h : Active D t) (same : c-c%2 = block t-block t%2)
    (src : AtIssue H t i e) (lt : (Cluster.pair D pos t 0).wait < i) :
    ∃ a, H.X.IsThread a ∧ H.X.ctaOf a = (1,c) ∧ H.X.Before a e := by
  obtain ⟨o,k,x,ho,fromO⟩ := src
  have pres : H.Present t i := ⟨_,_,_,ho⟩
  obtain ⟨u,hu,cu,_⟩ := peer h same (by decide : 0 < 512)
  have member : Cluster.Same t u := ⟨hu.launch.trans h.launch.symm,by rw [cu,same]⟩
  obtain ⟨b,hb⟩ := Cluster.returned (d:=Cluster.pair D pos t 0) h
    (Init.passed_last (emb t h) pres lt) (pres.before lt)
  obtain ⟨d,a,_,_,⟨v,ha⟩,first,_⟩ := ((rounds t h 0).completed h hb).2 u member
  refine ⟨a,⟨_,_,_,_,ha⟩,(cta hu ha).trans (by rw [cu]),first.trans ?_⟩
  obtain ⟨_,ev⟩ := hb
  have early : H.X.Before b o := .single (.inl (.inl
    ⟨.inl (by simp [blocks,acc?,ev,Op.mapR,Op.blocks]),H.po ev ho (.inl lt),
      .inl (by simp [acq,acc?,ev,Op.mapR,Op.acq])⟩))
  rcases fromO with rfl|iss
  · exact early
  exact early.trans (.single (.inl (.inr (.inl iss))))

include emb all hc in
theorem leaves (h : Active D t) :
    ∃ y n, H.X.ev y = .own t (t,n) 0 .exit ∧
      ∀ ⦃i k x o⦄, H.X.ev o = .own t (t,i) k x → x ≠ .exit → i < n := by
  obtain ⟨f,eq⟩ := Forward.all_exit h
  obtain ⟨_,_,path⟩ := (emb t h).finish (Main.complete all hc h)
  have get : (actions D t)[f.length]? = some (fixed exitRecord) := by simp [eq]
  obtain ⟨_,_,hr,⟨⟨rfl,_⟩,_⟩,_⟩ := path.lookup_action get
  obtain ⟨y,hy⟩ := all.own_event (t:=t) (i:=pos t f.length) (k:=0) (j:=0) (x:=.exit)
    (by rw [ownAt,hr]; rfl)
  refine ⟨y,_,hy,?_⟩
  obtain ⟨n,eqr,hn,len,_⟩ := History.exit_pos D H hy
  cases eqr
  intro i k x o he notExit
  obtain ⟨j,m,eqi,here⟩ := H.own he
  cases eqi
  obtain ⟨r,run,slot⟩ := Option.bind_eq_some_iff.mp here
  have lt := (List.getElem?_eq_some_iff.mp run).1
  by_contra bad
  rw [show i = pos t f.length by omega,hn] at run
  cases run
  cases k <;> cases m <;> simp at slot
  exact notExit slot.symm

include emb all hc in
theorem release (h : Active D t) (ev : H.X.ev q = .own t (t,i) k x)
    (blocker : H.X.blocks q) (prior : H.X.Before e q) :
    ∃ y, H.X.IsExit y ∧ H.X.ctaOf y = (1,block t) ∧ H.X.BaseOrBefore e y := by
  obtain ⟨y,n,hy,after⟩ := leaves emb all hc h
  have lt := after ev (by rintro rfl; simp [blocks,acc?,ev] at blocker)
  have endpt : H.X.IsExit y := ⟨_,_,_,hy⟩
  have quiet : ¬ H.X.WriteOnly y := fun w => by
    have wy := w.1
    simp [Writes,acc?,hy] at wy
  exact ⟨y,endpt,cta h hy,.inr (prior.trans
    (.single (.inl (.inl ⟨.inl blocker,H.po ev hy (.inl lt),
      .inr ⟨.inr (.inr (.inr endpt)),.inr (.inl quiet)⟩⟩))))⟩

end Lachesis.Backward.Main.Life
#print axioms Lachesis.Backward.Main.Life.opened
#print axioms Lachesis.Backward.Main.Life.release
