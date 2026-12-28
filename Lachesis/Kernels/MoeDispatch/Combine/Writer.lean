import Kernels.MoeDispatch.Combine.Deposit
import Kernels.MoeDispatch.Combine.StaticSuffix
import Kernels.MoeDispatch.LocalAccess

/-! # There are no later writes to shared memory

Project arbitrary continuations beyond the row barrier. This avoids
assuming that a shared scalar reply is correct while proving the
uniqueness of the store supplying it. -/

namespace Lachesis.Dispatch.Combine
open Front Exec
open AllReduce (sharedBytes)

variable {S : Launches} {C : Calls} {H : History S C} {route : Router}
    {R : Replay H route} {t u : S.Thread} {a : Routes} {v : Told}
    {i j k κ c b o n z : Nat} {name : String} {r : Record} {e w : H.E}
    {access : Lachesis.Access Location Empty .thread}

theorem Static.Local.excludes (private' : Static.Local κ r)
    (seen : AllReduce.Record.Has r k (.acc access)) (hw : access.op.writes = true)
    (shared : Share access.fp) : False := by
  obtain ⟨j,hj⟩ := seen
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨g,nm,x,y,hit⟩ := shared
  rcases private'.2 st (List.mem_of_getElem? hs) access (List.mem_of_getElem? hx) hw with
    closed|⟨_,_,eq⟩
  · simpa [Static.internal] using closed _ hit
  · rw [eq] at hit; simp [heapBytes] at hit

theorem Replay.Through.sharing (early : R.Through) (hc : t.1.val/8%6 = 5)
    (ev : H.X.ev e = .own t (t,i) k (.acc access)) (hw : H.X.Writes e)
    (hs : Share access.fp) :
    Sharing (S:=S) t C (forThread (S:=S) route t) (R.path t hc).data.vote i ((R.view t).recd i) ∧
    i < (R.view t).cut ∧ AllReduce.Record.Has ((R.view t).recd i) k (.acc access) := by
  let P := R.view t
  let p := R.path t hc
  obtain ⟨n,j,key,own⟩ := H.own ev
  obtain rfl : i = n := (Prod.mk.inj key).2
  obtain ⟨r,hr,ha⟩ := Option.bind_eq_some_iff.mp own
  have hit : AllReduce.Record.Has r k (.acc access) := ⟨j,ha⟩
  have no (hn : active (S:=S) t C)
      (cut : rowsStep (S:=S) t (forThread (S:=S) route t) < P.cut)
      (back : rowsStep (S:=S) t (forThread (S:=S) route t) < i) : False := by
    obtain ⟨hx,hu⟩ := H.combine_dims t hc
    have row : t.2.1.val < C.rows (t.1.val/48) (t.1.val%8) := by unfold active at hn; omega
    have q := (p.middle hn).here
    apply (Static.late_suffix hc rfl rfl row hu cut q.pc q.kn back hr).excludes hit _ hs
    simpa [Writes,acc?,ev,Warp.writes_mapR] using hw
  have cut : i < P.cut := by
    rcases early hc ev with lt|⟨hn,ok⟩
    · exact lt
    by_contra! late
    exact no hn ok (ok.trans_le late)
  have eq : P.recd i = r := Option.some.inj ((P.agree _ cut).symm.trans hr)
  have touch : Touch (P.recd i) := by
    obtain ⟨st,hs',hx⟩ := Option.bind_eq_some_iff.mp ha
    rw [eq]
    exact ⟨_,List.mem_of_getElem? hs',_,List.mem_of_getElem? hx,hs⟩
  obtain ⟨hn,kind⟩ := p.touch (cut.trans_le p.last) touch
  refine ⟨kind.resolve_right (fun h => no hn (h.trans cut) h),cut,?_⟩
  rw [eq]; exact hit

theorem Sharing.cta (h : Sharing (S:=S) t C a v i r)
    (hit : AllReduce.Record.Has r k (.acc access))
    (loc : (some κ,Loc.byte name (some (c,none)) b) ∈ access.fp) :
    c = t.2.1.val ∧ k = 0 := by
  obtain ⟨j,hj⟩ := hit
  cases h <;> cases k <;> cases j <;>
    simp [countWrite,sourceWrite,writeVec,AllReduce.sharedVec] at hj
  all_goals
    subst access
    simp [sharedBytes] at loc
    grind

theorem Sharing.deposits (h : Sharing (S:=S) t C a v i r) :
    ∃ name o n z, Deposit (S:=S) t C a i name o n z := by
  cases h with
  | count first => exact ⟨_,_,_,_,.count first⟩
  | pointer warp live => exact ⟨_,_,_,_,.ptr warp live⟩

def Emits (H : History S C) (t : S.Thread) (i : Nat) (e : H.E)
    (name : String) (o n z : Nat) : Prop :=
  H.X.ev e = .own t (t,i) 0 (.acc ⟨sharedBytes t.1.val t.2.1.val name o n,.write .weak z⟩)

theorem Deposit.issued
    (d : Deposit (S:=S) t C (forThread (S:=S) route t) i name o n z)
    (hc : t.1.val/8%6 = 5) (all : Block R t) :
    (H.runs t)[i]? = some (outputWord (S:=S) t name o n z) := by
  have live := all t rfl rfl
  rw [(R.view t).agree i (d.span.trans live.through)]
  exact congrArg some (d.on_path (R.path t hc) live.active (all.votes hc d.warp))

theorem Deposit.observed
    (d : Deposit (S:=S) t C (forThread (S:=S) route t) i name o n z)
    (hc : t.1.val/8%6 = 5) (all : Block R t) :
    ∃ e, Emits H t i e name o n z := by
  obtain ⟨j,_,_,_,le,ev⟩ := (all t rfl rfl).seen
  exact H.earlier ev (.inl (d.span.trans_le le)) (j:=0) (by rw [ownAt,d.issued hc all]; rfl)

theorem Block.unique (all : Block R t) (early : R.Through)
    (hc : t.1.val/8%6 = 5)
    (d : Deposit (S:=S) t C (forThread (S:=S) route t) i name o n z)
    (obs : Emits H t i e name o n z) :
    ∀ l ∈ sharedBytes t.1.val t.2.1.val name o n, ∀ f, ¬H.X.IsInit f → H.X.Writes f →
      H.X.In f l → f = e := by
  intro l hl f ni write hit
  obtain ⟨b,hb,rfl⟩ := sharedBytes.mem.mp hl
  obtain ⟨u,j,k,ac,hk,ev,loc⟩ := H.local_access ni (.inr write) hit
  have hu : u.1.val/8%6 = 5 := by rw [hk,hc]
  obtain ⟨sh,cut,seen⟩ := early.sharing hu ev write ⟨_,_,_,_,loc⟩
  obtain ⟨hx,rfl⟩ := sh.cta seen loc
  have peers := all.other (Fin.ext hk) hx.symm
  obtain ⟨nm,off,len,v,d'⟩ := sh.deposits
  obtain ⟨pos,inj,_,hn,_⟩ := H.graph
  have key (a : H.E) (hit : H.X.ev a = .own t (t,i) 0
      (.acc ⟨sharedBytes t.1.val t.2.1.val name o n,.write .weak z⟩)) : pos a = .own t i 0 0 := by
    obtain ⟨q,p,eq,hp,at_⟩ := Prog.own_name hn hit
    obtain rfl : i = q := (Prod.mk.inj eq).2
    rw [ownAt,d.issued hc all] at at_
    cases p
    · exact hp
    · simp [outputWord] at at_
  obtain ⟨q,p,eq,hp,at_⟩ := Prog.own_name hn ev
  obtain rfl : j = q := (Prod.mk.inj eq).2
  rw [ownAt,d'.issued hu peers] at at_
  cases p <;> simp [outputWord] at at_
  subst ac
  obtain ⟨b',hb',same⟩ := sharedBytes.mem.mp loc
  have rm : forThread (S:=S) route u = forThread (S:=S) route t := by
    unfold forThread; rw [hk,hx]
  rw [rm] at d'
  obtain ⟨rfl,rfl⟩ := d.unique d' hb hb' same
  exact inj (hp.trans (key e obs).symm)

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Block.unique
