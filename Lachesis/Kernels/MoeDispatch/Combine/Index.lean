import Kernels.MoeDispatch.Combine.Query
import Kernels.MoeDispatch.Combine.Select
import Kernels.MoeDispatch.Combine.Read
import Kernels.MoeDispatch.Send.Layout

/-! # Reading a map entry

Only lanes zero through seven load tickets. Other lanes of warp one
keep the negative sentinel and still take part in the ballot. -/

namespace Lachesis.Dispatch.Combine
open Front Flow

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    {i j r x u off : Nat} {a : Routes}

structure Maps (good : Record → Prop) (κ c r x u : Nat) (a : Routes) : Prop where
  index : u < 8 → Known good (cell κ r (At.indices c) x u) (a.ticket u)
  rank : a.active u → Known good (cell κ r At.ranks x u) (a.rank u)

theorem map_address (H : History S C) (t : S.Thread) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hx : x < C.rows j r) (hu : u < 8) (ho : off = At.ranks ∨ off = At.indices C.capacity) :
    C.buffer r r + off + (32*x + 4*u) < 2^64 ∧
      (S.prog.env t).elems (.sp .global) 4 1 (C.buffer r r + off + (32*x + 4*u)) =
        some [cell t.1.val r off x u] := by
  subst j r
  have rank := Nat.mod_lt t.1.val (by decide : 0 < 8)
  have reg := H.buffers_at t.1 rank
  have bound := reg.bound
  have align := H.contract.valid.buffer_aligned rank (t.1.val%8)
  have hs := H.contract.valid.step _ (H.contract.bound t.1)
  have lim := (hs.2.2.1 _ rank).trans hs.2.1
  have room := At.ranks_size C.capacity
  have hi : off ≤ At.indices C.capacity := by
    rcases ho with rfl|rfl
    · exact At.control_le _
    exact le_rfl
  have al : off%4 = 0 := by
    rcases ho with rfl|rfl
    · rfl
    unfold At.indices At.align
    omega
  rw [Nat.add_assoc]
  exact ⟨by omega,H.elems_heap t (.inl rfl) reg (k:=4) (u:=1)
    (o:=off+(32*x+4*u)) (by decide) (by omega) (by omega)⟩

def afterIndex (u i : Nat) := if u < 8 then i+11 else i+6

noncomputable def fetchIndex (κ : Fin S.launches.length) (C : Calls) (r x u i : Nat) (a : Routes) : Actions :=
  if u < 8 then
    [(i+6,field (S:=S) κ 4120 (C.buffer r r + At.indices C.capacity)),
     (i+10,oneRead (cell κ.val r (At.indices C.capacity) x u) (.num (a.ticket u)))]
  else []

def indexed (x u y : Nat) (a : Routes) : Regs :=
  (46,u)::(48,8*x+u)::(50,a.ticket u)::selected x (32+u) y

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1300000 in
theorem read_index (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (ok : AllowsParams (S:=S) t.1 allow) (hc : t.1.val/8%6 = 5)
    (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hx : x < C.rows j r) (hu : u < 32) (ha : a.Valid (C.slots j))
    (hm : Maps (Follows (S:=S) t.1 allow) t.1.val C.capacity r x u a)
    (p : T.Walk i i 59 0 (selected x (32+u) (C.tensor j r 6)) []) :
    T.Walk i (afterIndex u i) 70 0 (indexed x u (C.tensor j r 6) a)
      (fetchIndex (S:=S) t.1 C r x u i a) := by
  subst j r
  let j := t.1.val/48
  let r := t.1.val%8
  have rank := Nat.mod_lt t.1.val (by decide : 0 < 8)
  have hs := H.contract.valid.step _ (H.contract.bound t.1)
  have size := hs.2.1.trans H.contract.valid.room
  have small := hx.trans_le ((hs.2.2.1 _ rank).trans size)
  have p := p.alu (ns:=[32+u,4294967264]) (w:=u) h rfl rfl rfl rfl rfl
    (by rw [a_add]; omega)
  have p := p.alu (ns:=[x,3]) (w:=8*x) h rfl rfl rfl rfl rfl (by rw [a_shl (P:=8) rfl]; omega)
  have p := p.alu (ns:=[8*x,u]) (w:=8*x+u) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have p := p.alu (ns:=[32+u,39]) (w:=ind (7 < u)) h rfl rfl rfl rfl rfl
    (by rw [a_gtu,Nat.mod_eq_of_lt (by decide : 39 < 2^32),Nat.mod_eq_of_lt (by omega)]
        unfold ind; split_ifs <;> omega)
  have p := p.alu (ns:=[invalid]) (w:=invalid) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w:=ind (7 < u)) h rfl rfl rfl
  by_cases lane : u < 8
  · rw [ite_eq_left (ind_zero (by omega : ¬7 < u))] at p
    let b := C.buffer r r + At.indices C.capacity
    obtain ⟨lt,mem⟩ := map_address H t rfl rfl hx lane (.inr rfl)
    have p := read_field H h ok hc p rfl rfl rfl rfl (by decide) (table H t.1 hc).index
    have p := p.alu (ns:=[b]) (w:=b) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns:=[8*x+u,4]) (w:=32*x+4*u) h rfl rfl rfl rfl rfl
      (by rw [mulWide32 _ (by omega) (by decide)]; omega)
    have p := p.alu (ns:=[b,32*x+4*u]) (w:=b+(32*x+4*u)) h rfl rfl rfl rfl rfl
      (Nat.mod_eq_of_lt lt)
    have p := p.readKnown h rfl rfl
      (show some (ofInt 64 (↑(b+(32*x+4*u))+0)) = some (b+(32*x+4*u)) from
        congrArg some (ofInt_add (by omega) lt)) mem (hm.index lane) (Routes.ticket_lt ha size u)
    simp only [afterIndex,fetchIndex,lane,↓reduceIte]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right (ind_ne.mpr (by omega : 7 < u))] at p
    have off : ¬a.active u := fun h => lane (Routes.live_lane h)
    simp only [afterIndex,fetchIndex,lane,↓reduceIte,indexed,Routes.unused off]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Combine
