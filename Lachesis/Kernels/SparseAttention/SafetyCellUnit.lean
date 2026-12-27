import Kernels.SparseAttention.Secure
import Kernels.SparseAttention.MemoryHigh
import Proofs.Kit.Copy

/-! # Data accesses in a Tensor Memory unit

Only the Q transfer is a copy. Its source is in the shared buffer
below offset 204800. Other writes store numbers directly. -/

namespace Lachesis.SparseAttention.Safety
open Front Exec Memory

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j w p I h z c n s : Nat} {e : H.E} {r : Rec}
    {x : Option AsyncOperand} {b : Bool} {tick : Option MbOp} {S : Memory.Cursor}

structure UnitValue (H : History k d) (e : H.E) : Prop where
  data : H.X.Data e
  number : H.X.Writes e → ∃ n, H.X.wv e = .num n
  simple : H.X.Reads e → ¬H.X.Writes e

private theorem transfer (he : (k.prog d).Executes H.runs H.X)
    (bank : ∀ c o, o < 204800 → Sources H (sm c o))
    (occ : Occurs H e t n r) (recD : (H.runs t)[n]? = some r)
    (hs : s < 3) (hi : i < 18) (ev : Effect none r (Tree.cp t.1 s i .done))
    (iss : H.X.issueOf e ≠ none) : UnitValue H e := by
  obtain ⟨_,_,v,_,rfl⟩ := ev
  obtain ⟨a,ix,_,one,unitEv,complete⟩ := he.unit_events recD
  cases occ with
  | own h _ => exact (iss (by rw [issueOf,h])).elim
  | @unit u y op _ _ _ ev head _ _ =>
    obtain rfl := one _ _ head
    have read := unitEv 0 ⟨Layout.keys t.1 s i,.read .weak (.feed .src) (v.unit 0 0)⟩ rfl
    have cp := unitEv 1 ⟨rectangle t.1 (Layout.qCol i) 128 8,.copy 0⟩ rfl
    have rd : H.X.Reads (ix 0) := by rw [Reads,acc?,read]; rfl
    obtain ⟨j,bound,rfl⟩ := complete _ _ ev
    change j < 2 at bound
    rcases j with _|_|j
    · have no : ¬H.X.Writes (ix 0) := by rw [Writes,read,acc?,read]; simp [Op.mapR,Op.writes]
      exact ⟨Data.unit_read read,fun w => (no w).elim,fun _ => no⟩
    · refine ⟨Data.copy cp,fun _ => ?_,by intro r; rw [Reads,acc?,cp] at r; cases r⟩
      rw [wv,acc?,cp]
      change ∃ n, H.X.rv (ix 0) = .num n
      refine (H.ok.wf.rv_wf _ rd).number fun y l rf => ?_
      have hit := (H.ok.wf.rf_wf _ _ _ rf).2.2.2
      rw [In,Exec.fp,read] at hit
      change l ∈ Layout.keys t.1 s i at hit
      have inKeys := hit
      obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp hit
      obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp hit
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
      exact (bank _ _ (key_low hs hi inKeys) (Data.unit_read read).1 rf).1
    · omega

private def Plain (r : Rec) :=
  ∀ st ∈ r.unit, ∀ a ∈ st, a.op matches .write .weak _ | .read .weak (.feed _) _

private theorem plain (occ : Occurs H e t n r) (ok : Plain r)
    (iss : H.X.issueOf e ≠ none) : UnitValue H e := by
  cases occ with
  | own h _ => exact (iss (by rw [issueOf,h])).elim
  | @unit u _ a _ _ z he _ hz rename =>
    obtain ⟨st,hs,h⟩ := Option.bind_eq_some_iff.mp hz
    have member := ok _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? h)
    obtain ⟨name,t,i,j,eq⟩ := rename
    obtain ⟨fp,op⟩ := a
    obtain ⟨gp,x⟩ := z
    obtain ⟨rfl,ho⟩ := Access.mk.inj eq
    cases op <;> cases x <;> simp only [Op.mapR,reduceCtorEq] at ho
    all_goals try cases ho
    all_goals try cases ‹Strength Rd›
    all_goals try cases ‹Strength Wr›
    all_goals try cases ‹Use .unit›
    all_goals first | (cases member; done) | skip
    · have no : ¬H.X.Writes e := by rw [Writes,he,acc?,he]; simp [Op.writes]
      exact ⟨Data.unit_read he,fun wr => (no wr).elim,fun _ => no⟩
    · exact ⟨Data.unit_write he,fun _ => ⟨_,by rw [wv,acc?,he]⟩,
        by intro rd; rw [Reads,acc?,he] at rd; cases rd⟩

private theorem product_plain {m : Mma} {f as bs ds p a} :
    Plain (Layout.record m f as bs ds p a) := by
  intro st hs y hy
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_append.mp hy with read|write
  · obtain ⟨⟨⟨fp,op⟩,j⟩,_,rfl⟩ := List.mem_map.mp read
    rfl
  · obtain rfl := List.mem_singleton.mp write
    rfl

private theorem read_plain {ls : List Loc} (ev : Read t ls r) : Plain r := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := ev
  intro st hs y hy
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hy
  rfl

private theorem lane_plain (site : Memory.Lane t w I S r) (hit : Piece r (.cell c h z) x b) : Plain r := by
  cases site with
  | score _ _ ev | scaleIn _ _ _ ev | finalIn _ ev => exact read_plain ev
  | prob _ _ _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Piece] at hit
  | scaleOut _ _ _ _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    intro st hs y hy
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hy
    rfl
  | finalOut _ _ _ _ _ ev =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ev
    simp [Piece] at hit
  | send _ _ _ _ ev => exact (hit.noSend ev).elim


theorem unit_value (he : (k.prog d).Executes H.runs H.X)
    (bank : ∀ c o, o < 204800 → Sources H (sm c o))
    (clock : Bank.Clock H) (hit : H.X.In e (.cell c h z))
    (iss : H.X.issueOf e ≠ none) : UnitValue H e := by
  obtain ⟨t,n,r,S,tick,site⟩ := actualUnit clock hit iss
  obtain ⟨x,b,mem⟩ := site.occurs.member site.recd hit iss
  have piece := mem.piece
  have classes := site.site
  rcases classes with ⟨_,_,_,_,_,_,m⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ev⟩|
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,lane⟩
  · cases m with
    | commit _ ev =>
      obtain ⟨_,_,_,_,rfl⟩ := ev
      simp [Piece,Access.signal,mb,smBytesAt,sm] at piece
    | load _ ev => exact (piece.noLoad ev).elim
    | copy hi ev => exact transfer he bank site.occurs site.recd (by omega) hi ev iss
    | rotary _ _ ev | main _ _ _ ev | product _ _ _ ev =>
      refine plain site.occurs ?_ iss
      obtain ⟨_,_,_,_,rfl⟩ := ev
      exact product_plain
  · exact (piece.noGather ev).elim
  · exact (piece.noRotary ev).elim
  · exact plain site.occurs (lane_plain lane piece) iss

end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.unit_value
