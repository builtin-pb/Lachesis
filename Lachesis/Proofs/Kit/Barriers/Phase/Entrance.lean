import Proofs.Kit.Barriers.Phase.Observers

/-!
# A lane cannot use another word before acquiring the entry barrier

Number the posts and waits in the *lane's* projection. This gives a
strict predecessor of the instruction record, whether the later mark
is a post or wait and including the test in a wait instruction.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog

variable {Q R : Type} {c : Crew Q} {q : Q} {a : Schedule R LocalWord Nat}
  {w : LocalWord} {m r i : Nat} {code : EventList} {win : Nat → Nat}

theorem Prepared.meeting (h : Prepared c q a w m)
    (begins : (opening a).1 <+: code) (hr : r < c.roles) (hi : i < c.size r) :
    Meets (code.flatMap (c.portion win r i)) w (m+1) := by
  have start : Meets ((opening a).1.flatMap (c.portion win r i)) w (m+1) := by
    rw [Crew.flat]
    exact h.meets _ (c.member hr hi _)
  obtain ⟨rest,rfl⟩ := begins
  rw [List.flatMap_append]
  intro k hk
  obtain ⟨⟨u,one⟩,two⟩ := start k hk
  exact ⟨⟨u,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp one).1,one]⟩,
    by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp two).1,two]⟩

private theorem later {ps : List Pulse} {k : Nat} {p : Pulse}
    (h : Meets ps w (m+1)) (hit : ps[k]? = some p)
    (different : (∀ u, p ≠ .post w u) ∧ p ≠ .wait w none) : 2*m+1 < k := by
  by_contra! lo
  obtain ⟨⟨u,one⟩,two⟩ := h (k/2) (by omega)
  rcases show k = 2*(k/2) ∨ k = 2*(k/2)+1 from by omega with eq|eq <;> rw [eq] at hit
  · exact different.1 _ (Option.some.inj (hit.symm.trans one))
  exact different.2 (Option.some.inj (hit.symm.trans two))

namespace Chart
variable {Th Cta Clu L U E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L U} {G : Exec (ids Th Cta Clu L) E} {runs : Th → List (StepOut L)}
  {f : Chart Th L E} {p : Pulse} {n k : Nat} {e : E}

theorem entered (B : P.ExecutesUpTo runs G) (H : f.Reads c code runs G)
    (hr : r < c.roles) (hi : i < c.size r) (start : Meets (code.flatMap (c.portion f.winner r i)) w (m+1))
    (mark : (n,p) ∈ f.marks r i)
    (different : (∀ u, p ≠ .post w u) ∧ p ≠ .wait w none)
    {act} (he : G.ev e = .own (f.thread r i) (f.thread r i,n) k act) :
    ∃ v y, (f.marks r i)[2*m+1]? = some (v,.wait w none) ∧
      f.present G (f.thread r i) v y ∧ G.po y e ∧ G.Reads y := by
  obtain ⟨s,hs⟩ := List.mem_iff_getElem?.mp mark
  have obs := H.lane hr hi
  have before := later start (obs.get hs) different
  obtain ⟨v,first,lt⟩ := obs.prior hs before (start m (Nat.lt_succ_self _)).2
  obtain ⟨y,hy⟩ := B.acquire_before he (.inl lt) (H.waits (List.mem_of_getElem? first)).1 rfl rfl
  exact ⟨v,y,first,hy,B.order hy he (.inl lt),by simp [Exec.Reads,Exec.acc?,hy,ReadAt.access,Op.reads]⟩

end Chart

namespace Report

variable {Th Cta Clu L U E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L U} {G : Exec (ids Th Cta Clu L) E} {runs : Th → List (StepOut L)}
  {name : E → Name Th L} {f : Report Th L} {th : Nat → Nat → Th}
  {use : LocalWord → Bool} {b n : Nat} {z y : E} {T : List (Stamp LocalWord Nat)}

/-- The witnesses also determine the actual post in the initial tape. -/
def Installed (f : Report Th L) (G : Exec (ids Th Cta Clu L) E) (c : Crew Q)
    (th : Nat → Nat → Th) (b : Nat) (z : E) :=
  ∃ r i, r < c.roles ∧ i < c.size r ∧ f.Root G (th r i) b z

variable (hf : f.Valid runs name G) (h : Prepared c q a w m)
  (starts : ∀ r i, r < c.roles → i < c.size r →
    f.Starts (th r i) use ((c.lane r i (i == win r)).first a q).2.2)

include hf h starts

theorem Installed.unique (bound : ∀ r, r < c.roles → win r < c.size r)
    (inj : Function.Injective name)
    (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name))
    (one : f.Installed G c th b z) (two : f.Installed G c th b y) : z = y := by
  obtain ⟨r,i,hr,hi,first⟩ := one
  obtain ⟨s,j,hs,hj,second⟩ := two
  have mem {t e} (p : f.Root G t b e) {xs} (entry : f.Starts t use xs) :
      ∃ n, Pulse.init b n ∈ xs := by
    obtain ⟨k,hk,_,present,_⟩ := p
    exact ⟨_,entry.has hk present⟩
  obtain ⟨_,p⟩ := mem first (starts _ _ hr hi)
  obtain ⟨_,p'⟩ := mem second (starts _ _ hs hj)
  obtain ⟨rfl,rfl⟩ := h.lane bound hr hi hs hj p p'
  exact Root.unique hf inj hn (starts _ _ hr hi) (h.once bound hr hi) first second

theorem published (B : Exec.Protocol.Prefix P runs G)
    (begins : (opening a).1 <+: code)
    (front : (T.map Stamp.toPacket).Pairwise fun x y => x.role = y.role → y.word = w → x.word = w)
    (owns : b ∈ (c.roots q (opening a).1).map Prod.fst)
    (hr : r < c.roles) (hi : i < c.size r)
    (D : c.Indexed win code a.mode T)
    (mark : ((f.marks (th r i)).filter (selected use ∘ Prod.snd))[2*m+1]? =
      some (n,.wait w none))
    (acts :
      let chart := f.chart (fun t => (f.marks t).filter (selected use ∘ Prod.snd)) name th win
      let plan := (chart.layout c code G).plan a.mode T
      chart.Reads c code runs G ∧ chart.present G (th r i) n y ∧
      (∀ {k e}, plan.wait w k e → plan.Reached G w k e) ∧
      ∀ {e}, plan.Arr w e → G.IsThread e ∧ G.obj e ∧ G.Reads e ∧ G.tcgen05 e = false) :
    ∃ z, f.Installed G c th b z ∧ G.wv z = (a.mode (.mb b)).state 0 ∅ ∧ G.BasePath z y := by
  obtain ⟨H,hy,pub,ordinary⟩ := acts
  obtain ⟨s,j,v,hs,hj,init,_,state⟩ := h.owner (win := win) H.winner owns
  obtain ⟨e,_,_,sent,arr,source,sync⟩ := Chart.receives H D front pub hr hi hs hj
    (h.meeting begins hr hi) (h.meeting begins hs hj) (Nat.lt_succ_self m) mark hy
  obtain ⟨xs,ys,eq,le⟩ := h.before _ (c.member hs hj _) _ _ init
  obtain ⟨thread,obj,read,plain⟩ := ordinary arr
  obtain ⟨z,root,result,path⟩ := Starts.publish hf (starts _ _ hs hj) B sent eq le source thread obj read plain sync
    (Exec.not_restrictedFence_acc hy)
  exact ⟨z,⟨s,j,hs,hj,root⟩,result.trans state.symm,path⟩

end Report

end Lachesis.Flow.Barriers
