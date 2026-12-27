import Kernels.SparseAttention.SharedPWord
import Kernels.SparseAttention.MemoryPiece
import Kernels.SparseAttention.OutputFootprint

/-! # The shared-memory actions of the four consumer warps

The transfer meetings touch no shared data. Each TMA sender reads a
single output strip and writes an allocated global buffer. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {x : H.E}
    {i z w p c I a b v : Nat} {r : Rec} {s : Cursor} {tick : Option MbOp}

private theorem transfer_off {op : AsyncOp} {m pc arg : Nat}
    {u : Told} {yes : Bool} {ls : List (Access Loc Nat .unit)}
    (occ : Occurs H x t i ⟨[.issue op] ::
      (Tree.meetRecord t m pc arg false yes [] true u).own,[ls]⟩)
    (hit : H.X.In x (sm c z)) : H.X.issueOf x ≠ none := by
  cases occ with
  | @own p j y hx ha =>
    obtain ⟨st,hs,hm⟩ := Option.bind_eq_some_iff.mp ha
    have el := List.mem_of_getElem? hs
    have ey := List.mem_of_getElem? hm
    rcases List.mem_cons.mp el with rfl|el
    · simp at ey
    unfold Tree.meetRecord at el
    split at el <;> simp [StepOut.fail,Tree.met] at el
    all_goals rcases el with rfl|rfl <;> simp at ey
    all_goals subst y; simp [Exec.In,Exec.fp,hx,Ev.fp,sm] at hit
  | unit hx _ _ _ => rw [Exec.issueOf,hx]; nofun

private theorem read_off {ls : List Loc} (occ : Occurs H x t i r)
    (hr : (H.runs t)[i]? = some r) (hit : H.X.In x (sm c z))
    (read : Read t ls r) (absent : sm c z ∉ ls) : False := by
  have ne : H.X.issueOf x ≠ none := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := read
    exact transfer_off occ hit
  obtain ⟨_,_,site⟩ := occ.member hr hit ne
  exact absent (site.piece.tcRead read).1

theorem row_lt {s q n : Nat} {xs : List Nat} (setup : Setup k d)
    (v : Visit k s q n xs w p I) (hs : s < rows k) : w < rows k := by
  induction v with
  | here => assumption
  | later ans _ ih => exact ih (setup.answer_yes ans).2.2.2.2

inductive LaneByte (H : History k d) (t : Thread k) (i c z w I : Nat) (x : H.E) :
    Cursor → Prop
  | prob {j a} (hj : j < tiles k w) (ha : a < 4)
      (word : Publication.Word H t i c z a x) :
      LaneByte H t i c z w I x (powerPos t (I+j) j a)
  | chunk {a v live} (ha : a < 4) (hv : v < 8) (cta : t.1.val = c)
      (inside : sm c z ∈ smBytesAt t.1 (Output.dest ((I+tiles k w-1)%3) t.2 a v) 16)
      (event : ∃ val, H.X.ev x = .own t (t,i) 0
        (.acc ⟨smBytesAt t.1 (Output.dest ((I+tiles k w-1)%3) t.2 a v) 16,.write .weak val⟩))
      (recd : ∃ r y, (H.runs t)[i]? = some r ∧ r.own[0]? = some [y] ∧ Cursor.isStore r = true) :
      LaneByte H t i c z w I x (chunks t (I+tiles k w-1) live a v)
  | send {a live} (ha : a < 4) (hw : wp t < 2) (chosen : elected t) (cta : t.1.val = c)
      (inside : sm c z ∈ Box.Head.out.bank t.1 ((I+tiles k w-1)%3) (Output.strip (wp t) a))
      (event : ∃ e val, H.X.ev e = .own t (t,i) 0 (.issue .bulkGroup) ∧
        H.X.ev x = .unit e ⟨Box.Head.out.bank t.1 ((I+tiles k w-1)%3)
          (Output.strip (wp t) a),.read .weak (.feed .src) val⟩)
      (recd : ∃ r y, (H.runs t)[i]? = some r ∧ r.own[0]? = some [y] ∧ Cursor.isIssue r = true) :
      LaneByte H t i c z w I x (chunks t (I+tiles k w-1) live a 8)

private theorem sentEvent {live : Bool} (hr : w < rows k) (ha : a < 4) (hw : wp t < 2)
    (chosen : elected t) (site : Effect none r (Tree.oStore k t.1 w ((I+tiles k w-1)%3)
      (Output.strip (wp t) a) .done))
    (occ : Occurs H x t i r) (hr' : (H.runs t)[i]? = some r) (hit : H.X.In x (sm c z)) :
    LaneByte H t i c z w I x (chunks t (I+tiles k w-1) live a 8) := by
  obtain ⟨_,_,u,_,rfl⟩ := site
  cases occ with
  | @own p j y hx hm =>
    cases p <;> cases j <;> simp [storeRec] at hm
  | @unit issue y access idx j a' hx he hm same =>
    have eq : y = .issue .bulkGroup := by
      obtain ⟨_,n,eq,h⟩ := H.own he
      cases eq
      rw [own_at hr'] at h
      cases n <;> simp [storeRec] at h
      exact h.symm
    subst y
    obtain ⟨st,hs,hh⟩ := Option.bind_eq_some_iff.mp hm
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hs)
    have hs : sm c z ∈ a'.fp := by
      rw [← same.fp.1]
      simpa [Exec.In,Exec.fp,hx] using hit
    rcases List.mem_cons.mp (List.mem_of_getElem? hh) with rfl|h
    · have c' : t.1.val = c := by
        obtain ⟨_,_,eq⟩ := List.mem_map.mp hs
        exact (Prod.mk.inj (Option.some.inj (Loc.byte.inj eq).2.1)).1
      refine .send ha hw chosen c' hs ⟨_,u.unit 0 1,he,?_⟩ ⟨_,_,hr',rfl,rfl⟩
      obtain ⟨_,_,_,_,h⟩ := same
      rcases access with ⟨fp,op⟩
      cases op <;> simp [Op.mapR] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact hx
    · obtain rfl := List.mem_singleton.mp h
      obtain ⟨_,_,al⟩ := Output.inside H.setup hr hw ha hs
      obtain ⟨_,_,_,_,_,eq⟩ := allocLoc_byte al
      cases eq

theorem Lane.byte (site : Lane t w I s r) (hr : w < rows k)
    (occ : Occurs H x t i r) (hr' : (H.runs t)[i]? = some r) (hit : H.X.In x (sm c z)) :
    LaneByte H t i c z w I x s := by
  cases site with
  | score _ _ ev => exact (read_off occ hr' hit ev (by simp [sm])).elim
  | prob hj ha f ev => exact .prob hj ha (Publication.vector hit (f := f) ev hr' occ)
  | scaleIn _ _ _ ev => exact (read_off occ hr' hit ev (by simp [Scale.cells,sm])).elim
  | scaleOut _ _ _ _ ev =>
    have ne : H.X.issueOf x ≠ none := by
      obtain ⟨_,_,_,_,rfl⟩ := ev
      exact transfer_off occ hit
    obtain ⟨_,_,member⟩ := occ.member hr' hit ne
    have h := (member.piece.tcStore ev).1
    simp [Scale.cells,sm] at h
  | finalIn _ ev => exact (read_off occ hr' hit ev (by simp [Output.cells,sm])).elim
  | send ha hw chosen _ ev => exact sentEvent hr ha hw chosen ev occ hr' hit
  | finalOut ha hv _ _ _ ev =>
    obtain ⟨_,_,_,_,val,_,rfl⟩ := ev
    cases occ with
    | unit _ _ hm _ => simp at hm
    | @own p j y hx hm =>
      cases p <;> cases j <;> simp at hm
      subst y
      have h := hit
      simp only [Exec.In,Exec.fp,hx,Ev.fp] at h
      refine .chunk ha hv ?_ h ⟨_,hx⟩ ⟨_,_,hr',rfl,rfl⟩
      obtain ⟨_,_,eq⟩ := List.mem_map.mp h
      exact (Prod.mk.inj (Option.some.inj (Loc.byte.inj eq).2.1)).1

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Lane.byte
