import Kernels.SparseAttention.BankRules

/-! # A performed issue has its unit's payment even at a stall -/

namespace Lachesis.SparseAttention.Bank
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k} {w : Address}
  {i j m n o p s : Nat} {e a q z : H.E} {v : Val} {b : MbCount} {c : Fin k.nctas}

private theorem signal {r : Rec} {op : AsyncOp} {upd : Upd}
    (here : H.Here t i) (hr : (H.runs t)[i]? = some r)
    (head : r.own[0]? = some [.issue op])
    (next : (r.unit[0]?).bind (·[j]?) = some (.signal (mb t.1 o) upd v)) :
    ∃ a, Pays H t i o a upd := by
  have own : ownAt H.runs t i 0 0 = some (.issue op) := by rw [own_at hr,head];rfl
  obtain ⟨x,hx⟩ := here i le_rfl own
  obtain ⟨a,y,f,ha,hy,n,eq⟩ := H.units hx hr next own
  have g : CLC.renamed (H := H) f (.signal (mb t.1 o) upd v) := ⟨n,t,i,0,eq⟩
  rw [g.signal] at ha
  exact ⟨a,.signal hy ha⟩

theorem Clock.paid (C : Clock H) (here : H.Here t i) (site : H.AtTick t i (.arrive o m s))
    (cell : Cell o) (idx : Index (flags H.runs t.1 o m) o s p) :
    ∃ a, Seat H t i o m p a s := by
  obtain ⟨_,hr,tag,origin⟩ := C.tag site
  suffices ∃ a, Pays H t i o a ((mode (flags H.runs t.1 o m) o).upd p) by
    obtain ⟨a,h⟩ := this
    exact ⟨a,site,idx,h⟩
  cases tag with
  | request => exact (Nat.lt_irrefl _ cell.2).elim
  | @arrive _ _ _ v _ hs =>
    rw [idx.announced (C.pledged site cell hs)]
    obtain ⟨a,ha⟩ := here i le_rfl (p := 0) (q := 0)
      (z := CLC.arrival t.1 o (pledge o) v) (by rw [own_at hr]; rfl)
    exact ⟨a,.own ha trivial⟩
  | @complete _ _ _ v _ box hs =>
    rw [Index.skipped (H := H) (t := t) idx hs box (origin.skip (H := H) (t := t) box hs)]
    obtain ⟨a,ha⟩ := here i le_rfl (p := 0) (q := 0)
      (z := .acc ⟨mb t.1 o,.rmw (.strong (.relaxed,.relaxed) .cluster) (.mb 0 (-8192)) none v⟩)
      (by rw [own_at hr]; rfl)
    exact ⟨a,.own ha trivial⟩
  | @tile _ _ _ _ _ _ _ v _ box hs _ _ _ =>
    rw [Index.copy (H := H) (t := t) idx hs box (fun hg =>
      origin.skip (H := H) (t := t) hg hs)]
    exact signal (j := 2) (v := v) here hr rfl rfl
  | @commit _ _ v _ box =>
    rw [Index.committed (H := H) (t := t) idx box]
    exact signal (j := 0) (v := v) here hr rfl rfl
  | @rotary _ _ v =>
    rw [idx.announced (C.pledged site cell (fun e => (e rfl).elim))]
    exact signal (j := 0) (v := v) here hr rfl rfl

end Lachesis.SparseAttention.Bank
