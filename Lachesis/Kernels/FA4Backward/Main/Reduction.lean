import Kernels.FA4Backward.Main.ReduceBulk
import Kernels.FA4Backward.Contribution

/-! # A reduction record gives one actual update for each destination

Use the launch's complete record at the elected lane. Project to a
four-byte word independently of the strip size. Uniqueness is among
all events of the same instruction, including when two successive
records in the log happen to be identical. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {x : Buffer} {p a k j i : Nat} {u : Told} {ls dst : List Loc}

theorem word (h : Active D t) (full : bytesAt D.A.ℓ a (4*k) = some dst) (hj : j < k)
    (part : bytesAt D.A.ℓ (a+4*j) 4 = some ls) :
    Bulk.word (D.localBytes t a (4*k)) j = ls.map (some 1,·) := by
  rw [Setup.localBytes,full,Option.getD_some,h.launch,Bulk.word_map]
  apply congrArg (List.map (some 1,·))
  obtain ⟨len,all⟩ := mapM_getElem? full
  obtain ⟨size,get⟩ := mapM_getElem? part
  have bound := Bulk.word_length (len.trans List.length_range) hj
  apply List.ext_getElem
  · exact bound.trans (size.trans List.length_range).symm
  intro b hb hb'
  have small : b < 4 := hb.trans_eq bound
  have a₁ := all (4*j+b)
  have a₂ := get b
  rw [List.getElem?_range (by omega : 4*j+b < 4*k),Option.bind_some] at a₁
  rw [List.getElem?_range small,Option.bind_some,Nat.add_assoc] at a₂
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hb,← List.getElem?_eq_getElem hb',
    Bulk.word_byte small,← a₁,← a₂]

/-- Applicable to both the 1024-word and the 4096-word transfers.
The value premise concerns the shared read alone. The RMW's old
value can be anything permitted by the execution. -/
theorem event (h : Active D t) (ex : S.prog.Executes H.runs H.X)
    (hr : (H.runs t)[i]? = some (Reduce.bulk D t p a k u))
    (lo : D.c.base x ≤ a) (hi : a+4*k ≤ D.c.base x + D.c.bytes x)
    (hj : j < k) (part : bytesAt D.A.ℓ (a+4*j) 4 = some ls) :
    ∃ o r e, H.X.ev o = .own t (t,i) 0 (.issue .bulkGroup) ∧
      H.X.ev r = .unit o ⟨sharedBytes (block t) p (4*k),.read .weak (.feed .src) (u.unit 0 0)⟩ ∧
      H.X.ev e = .unit o (Bulk.update (D.localBytes t a (4*k)) add
        (u.unit 0 0) (u.unit 0 (j+1)) j) ∧
      H.X.fp e = ls.map (none,·) ∧
      (∀ z, (u.unit 0 0).part 32 j = some z → H.Contribution ls (block t) z e) ∧
      ∀ o' w, H.X.ev o' = .own t (t,i) 0 (.issue .bulkGroup) →
        H.X.issueOf w = some o' → H.X.Writes w → H.X.Overlap w e → w = e := by
  have eq : D.c.base x + (a-D.c.base x) = a := Nat.add_sub_of_le lo
  obtain ⟨_,ws,full,_⟩ := D.inv.buffer_bytes D.ls D.adm
    (x:=x) (o:=a-D.c.base x) (by omega : 0 < 4*k) (by omega)
  rw [eq] at full
  have raw := word h full hj part
  unfold Reduce.bulk at hr
  obtain ⟨o,r,ev,own,read,upd,_,issuer,cover⟩ := Bulk.events ex hr
  have fp (b : Nat) (hb : b < k) :
      H.X.fp (ev b) = Bulk.word (ws.map ((none : Option Nat),·)) b := by
    rw [(Bulk.update_mem (upd b hb)).2.2,← Bulk.word_map,Setup.localBytes,full,
      Option.getD_some,D.inv.mapped_bytes D.ls full]
  refine ⟨o,r,ev j,own,read,upd j hj,?_,?_,?_⟩
  · rw [(Bulk.update_mem (upd j hj)).2.2,raw,← h.launch,D.inv.mapped_bytes D.ls part]
  · intro z hz
    exact ⟨t,i,o,_,_,_,j,Prod.ext h.launch rfl,own,upd j hj,raw,hz⟩
  intro o' w own' src wr overlap
  have eq := issuer o' _ own'
  subst o'
  obtain ⟨b,hw⟩ := Exec.unitOf_some src
  rcases cover w b hw with e | ⟨l,hl,e⟩
  · subst w
    simp [Exec.Writes,Exec.acc?,read,Op.writes] at wr
  subst w
  obtain ⟨v,left,right⟩ := overlap
  rw [Exec.In,fp l hl] at left
  rw [Exec.In,fp j hj] at right
  have nd : (ws.map ((none : Option Nat),·)).Nodup :=
    (bytesAt.distinct full).map (fun _ _ e => (Prod.mk.inj e).2)
  exact congrArg ev (Bulk.word_unique nd left right)

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.event
