import Kernels.SparseAttention.HangCell
import Kernels.SparseAttention.HangHouse

/-! # At most one grant and one return can touch a cell -/

namespace Lachesis.SparseAttention.Grant
open Front History Progress Warp

inductive Edge {k : KLaunch} {d : KDecoded} (H : History k d) (c : Nat) (x : H.E) :
    Bool → Prop
  | grant {t : Thread k} {i : Nat} {u : Told} {p : Pick} {b : Nat} {v : Val}
      (block : t.1.val = c) (warp : wp t = 2) (lane : ln t = 0)
      (record : (H.runs t)[i]? = some (grantRecord t u p))
      (event : H.X.ev x = .own t (t,i) 3
        (.acc ⟨rectangle c 0 128 512,.rmw .weak (.alloc b 16) none v⟩)) :
      Edge H c x false
  | free {t : Thread k} {i m : Nat} {u : Told} {v : Val} {r : Rec}
      (block : t.1.val = c) (warp : wp t = 3) (lane : ln t = 0)
      (record : (H.runs t)[i]? = some r)
      (shape : r = returnRecord t m u ∨ r = (returnRecord t m u).fail)
      (last : m+1 = (H.agenda t).length)
      (event : H.X.ev x = .own t (t,i) 2
        (.acc ⟨rectangle c 0 128 512,.rmw .weak (.dealloc 0 0 16) none v⟩)) :
      Edge H c x true

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c h z i j : Nat}
    {x y : H.E} {b : Bool} {t : Thread k}

theorem edge (hit : H.X.In x (.cell c h z)) (ni : ¬H.X.IsInit x) (own : H.X.issueOf x = none) :
    ∃ b, Edge H c x b := by
  obtain ⟨t,i,r,hc,hl,hr,h,ev⟩ := cell hit ni own
  rcases ev with ⟨_,_,hw,_,he⟩|⟨_,hw,_,he⟩
  · cases h with
    | grant => exact ⟨false,.grant hc hw hl hr he⟩
    | free h => omega
    | release _ u eq =>
      obtain ⟨_,l,hj,at_⟩ := H.own he
      cases hj
      rw [own_at hr] at at_
      rcases eq with rfl|rfl <;> cases l <;> cases at_
  · cases h with
    | grant h | release h => omega
    | free _ _ last _ shape => exact ⟨true,.free hc hw hl hr shape last he⟩

private theorem position {m : Nat} {r : Rec} {u : Told} {a : Access Loc Empty .thread}
    (shape : r = returnRecord t m u ∨ r = (returnRecord t m u).fail)
    (site : (r.own[2]?).bind (·[j]?) = some (.acc a))
    (hit : Loc.cell c h z ∈ a.fp) : j = 1 := by
  rcases j with _|_|j
  · rcases shape with rfl|rfl <;> cases site <;> cases List.mem_singleton.mp hit
  · rfl
  · rcases shape with rfl|rfl <;> cases site

theorem Edge.unique (a : Edge H c x b) (b' : Edge H c y b)
    (hx : H.X.In x (.cell c h z)) (hy : H.X.In y (.cell c h z)) : x = y := by
  cases a with
  | grant hc hw hl hr he =>
    cases b' with
    | grant hc' hw' hl' hr' he' =>
      have same := same_leader (hc'.trans hc.symm) (hw'.trans hw.symm) (hl'.trans hl.symm)
      cases same
      obtain rfl := grant_index hr hr'
      exact CLC.one_own he he' hr ⟨_,by simp [grantRecord,Tree.allocTail,Tree.met,hl]; rfl⟩
  | @free t i m u _ r hc hw hl hr shape last he =>
    cases b' with
    | @free t' i' m' u' _ r' hc' hw' hl' hr' shape' last' he' =>
      have same := same_leader (hc'.trans hc.symm) (hw'.trans hw.symm) (hl'.trans hl.symm)
      subst t'
      have offer : MeetR r (.meet t.1 (wp t) full m) ⟨2150,Nat.pair 512 0⟩ u.ins := by
        exact ⟨0,0,by rcases shape with rfl|rfl <;> rfl⟩
      have offer' : MeetR r' (.meet t.1 (wp t) full m') ⟨2150,Nat.pair 512 0⟩ u'.ins := by
        exact ⟨0,0,by rcases shape' with rfl|rfl <;> rfl⟩
      have eq : m' = m := by omega
      subst m'
      have same : i' = i := H.once hr' hr offer' offer
        ((Loc.meet.inj (H.count hr' offer').choose_spec).2.2.2.symm.trans
          (Loc.meet.inj (H.count hr offer).choose_spec).2.2.2)
      subst i'
      obtain ⟨_,inj,_,hn,_⟩ := H.graph
      obtain ⟨_,l,eq1,h1,z1⟩ := Prog.own_name hn he
      obtain ⟨_,l',eq2,h2,z2⟩ := Prog.own_name hn he'
      cases eq1; cases eq2
      rw [own_at hr] at z1 z2
      rw [Exec.In,Exec.fp,he] at hx
      rw [Exec.In,Exec.fp,he'] at hy
      rw [position shape z1 hx] at h1
      rw [position shape z2 hy] at h2
      exact inj (h1.trans h2.symm)

end Lachesis.SparseAttention.Grant
#print axioms Lachesis.SparseAttention.Grant.Edge.unique
