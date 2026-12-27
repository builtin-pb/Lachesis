import Kernels.SparseAttention.SafetyFirst

/-! # Feeding MMA reads on the issuer by pipeline order -/

namespace Lachesis.SparseAttention.Safety
open Front Memory Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {c h z i j w p I : Nat} {e : H.E} {x : Option AsyncOperand}
    {op : AsyncOp} {S : Memory.Cursor} {a : Region}

theorem earlier_issue (he : (k.prog d).Executes H.runs H.X)
    (ready : Region.PriorWrite a t.1 (Tree.program t (tasks k H.runs t.1)))
    (col : a.columns z) (lo : h < 128) (hit : H.X.In e (.cell t.1 h z))
    (use : Tensor H e t i w p I h z S op x false)
    (need : ∀ tick (r : Rec), r.own[0]? = some [.issue op] → r.unit ≠ [] →
      (x = some .acc → Region.acc r) → a.uses tick r)
    (order : Exec.pipes (a.writer,none) (op,x) = true) : EarlierWrite H t.1 h z e := by
  obtain ⟨u,head,issued⟩ := use.body.head
  obtain ⟨ac,hac⟩ := Exec.unitOf_some issued
  obtain ⟨t',i',r,y,n,b,q,ea,hr,mem,eq⟩ := CLC.unit_at hac
  cases head.symm.trans ea
  obtain ⟨r',hr',one⟩ := use.one
  cases hr.symm.trans hr'
  have here : Occurs H e t i r := .unit hac head mem eq
  have iss : H.X.issueOf e ≠ none := by rw [issued]; nofun
  obtain ⟨arg,wr,slot⟩ := here.member hr hit iss
  obtain ⟨st,hs,item,hm,_,ox,_⟩ := slot.piece
  have shape : ∃ tail, r.own = [.issue op] :: tail := by
    cases hy : r.own with
    | nil => simp [hy] at one
    | cons stage tail => exact ⟨tail,by rw [hy] at one; cases one; rfl⟩
  obtain ⟨_,shape⟩ := shape
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨_,_,act,_,_,path,node⟩ := script.locate here.past hr here.nonempty
  have requested := need act.tick r one (List.ne_nil_of_mem hs) (fun acc =>
    ⟨_,hs,_,hm,ox.trans ((slot.fromIssue shape).operand.symm.trans (use.body.operand.trans acc))⟩)
  obtain ⟨j,lt,f,writer,hf⟩ := Region.prior he col lo (Region.earlier ready path node requested)
  obtain ⟨_,_,hw⟩ := writer.head
  exact ⟨f,hf,by rw [hw]; nofun,writer.writes.mpr rfl,
    writer.pipe use.body lt hf hit order (fun _ => nofun) use.site.noMap⟩

end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.earlier_issue
