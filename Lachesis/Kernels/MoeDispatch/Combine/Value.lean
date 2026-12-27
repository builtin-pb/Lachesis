import Kernels.MoeDispatch.Combine.Writer

/-! # The count and pointer returned to a combining thread -/

namespace Lachesis.Dispatch.Combine
open Front Exec
open AllReduce (sharedBytes)

variable {S : Launches} {C : Calls} {H : History S C} {route : Router}
    {R : Replay H route} {t u : S.Thread} {a : Routes}
    {i j k o n z : Nat} {name : String} {e w : H.E} {v : Val} {l : List Location}

theorem Expected.writer
    (expected : Expected (S:=S) t C (forThread (S:=S) route t) l z)
    (H : History S C) (hc : t.1.val/8%6 = 5) (shared : Share l) :
    ∃ u : S.Thread, ∃ i name o n, u.1 = t.1 ∧ u.2.1.val = t.2.1.val ∧
      l = sharedBytes t.1.val t.2.1.val name o n ∧
      Deposit (S:=S) u C (forThread (S:=S) route u) i name o n z := by
  cases expected with
  | index | rank => simp [Share,cell,heapBytes] at shared
  | count =>
    obtain ⟨u,hk,hx,hu⟩ := first_warp H t hc (by decide : 0 < 32)
    refine ⟨u,countStep (S:=S) u,countName,0,4,hk,hx,rfl,?_⟩
    have same : forThread (S:=S) route u = forThread (S:=S) route t := by
      unfold forThread; rw [congrArg Fin.val hk,hx]
    rw [same]
    exact .count hu
  | ptr k hk =>
    let a := forThread (S:=S) route t
    obtain ⟨live,place⟩ := picked hk
    obtain ⟨u,id,hx,hu⟩ := first_warp H t hc ((Routes.live_lane live).trans (by decide))
    refine ⟨u,sourceStep (S:=S) u,sourcesName,8*k,8,id,hx,rfl,?_⟩
    have same : forThread (S:=S) route u = a := by
      unfold a forThread; rw [congrArg Fin.val id,hx]
    have on_ : a.active u.2.2.val := by rw [hu]; exact live
    have idx : indexOf a u.2.2.val = k := by rw [hu]; exact place
    have eq := (placement on_ C (u.1.val/48) (u.1.val%8)).2
    rw [idx,congrArg Fin.val id] at eq
    have d : Deposit (S:=S) u C a (sourceStep (S:=S) u) sourcesName
        (8*indexOf a u.2.2.val) 8 (a.ptr C (u.1.val/48) (u.1.val%8) u.2.2.val) := .ptr on_
    rw [idx,congrArg Fin.val id,eq] at d
    rw [same]
    exact d

theorem Deposit.ordinal {ok : Record → Prop} {P : H.Prefix t ok}
    (d : Deposit (S:=S) t C a i name o n z) (p : Plan P a)
    (hn : active (S:=S) t C) (cut : rowsStep (S:=S) t a < P.cut) :
    H.barIndex t i ≤ 1 ∧ ¬H.barAt t i := by
  have lt := d.span.2.trans cut
  constructor
  · by_contra! h
    obtain ⟨k,hk,arr,index⟩ := H.barIndex_before t h
    have eq := p.before_rows hn (hk.trans lt) (hk.trans d.span.2) arr
    rw [eq,p.initial_zero (d.span.1.trans lt)] at index
    contradiction
  intro arr
  exact d.span.1.ne (p.before_rows hn lt d.span.2 arr).symm

theorem Block.source (all : Block R t) (early : R.Through)
    (hc : t.1.val/8%6 = 5)
    (late : rowsStep (S:=S) t (forThread (S:=S) route t) < i)
    (expected : Expected (S:=S) t C (forThread (S:=S) route t) l z)
    (shared : Share l)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨l,.read .weak .ret v⟩)) :
    ∃ b name o n, H.X.fp e = sharedBytes t.1.val t.2.1.val name o n ∧
      H.X.fp b = H.X.fp e ∧ H.X.Writes b ∧ ¬H.X.IsInit b ∧ H.X.wv b = .num z ∧
      z < 2^(8*n) ∧ H.X.Cause b e ∧
      ∀ l ∈ H.X.fp e, ∀ f, ¬H.X.IsInit f → H.X.Writes f → H.X.In f l → f = b := by
  obtain ⟨u,j,name,o,n,hk,hx,rfl,d⟩ := expected.writer H hc shared
  have hu : u.1.val/8%6 = 5 := by rw [hk,hc]
  have peers := all.other hk hx
  obtain ⟨b,hb⟩ := d.observed hu peers
  unfold Emits at hb
  have reached := all u hk hx
  have here := all t rfl rfl
  have fp : H.X.fp e = sharedBytes t.1.val t.2.1.val name o n :=
    (fp_own ev).trans sharedBytes.mapped
  have same : H.X.fp b = H.X.fp e := by
    rw [fp,(fp_own hb).trans sharedBytes.mapped,congrArg Fin.val hk,hx]
  obtain ⟨lo,na⟩ := d.ordinal (R.path u hu) reached.active reached.through
  have hi := (R.path t hc).after_rows here.active here.through late
  have before : H.X.Cause b e := H.bar_cause hb ev hk hx (lo.trans_lt hi) na
    (ad:=by simp [Exec.address,Ev.fp,hb,ev,congrArg Fin.val hk,hx])
  refine ⟨b,name,o,n,fp,same,by rw [Writes,acc?,hb]; rfl,by simp [IsInit,hb],
    by rw [wv,acc?,hb]; rfl,d.fits H (R.path u hu).valid,before,?_⟩
  have eq := peers.unique early hu d hb
  rw [congrArg Fin.val hk,hx] at eq
  rw [fp]
  exact eq

theorem Block.value (all : Block R t) (early : R.Through)
    (hc : t.1.val/8%6 = 5)
    (late : rowsStep (S:=S) t (forThread (S:=S) route t) < i)
    (expected : Expected (S:=S) t C (forThread (S:=S) route t) l z)
    (shared : Share l)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨l,.read .weak .ret v⟩)) :
    v = .num z := by
  obtain ⟨b,name,o,n,fp,same,write,ni,val,lt,before,only⟩ :=
    all.source early hc late expected shared ev
  have answer := H.shared_value fp same
    (by rw [Exec.Reads,acc?,ev]; rfl)
    (by simp [Writes,acc?,ev,Op.writes])
    write ni val lt before only
  rw [rv,acc?,ev] at answer
  exact answer

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Block.value
