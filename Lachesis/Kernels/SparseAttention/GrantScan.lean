import Kernels.SparseAttention.GrantRule

/-! # Completion evidence carried along actual prefixes -/

namespace Lachesis.SparseAttention.Grant
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j m n l z : Nat} {r : Rec} {s u : Stage} {b : Bool} {q last : Tree}
    {rs : List Rec} {ts : List (Option Tree.Item)}

def Done (H : History k d) (t : Thread k) (i j : Nat) (b : Bool) : Prop :=
  ∃ m n x y, i < m ∧ m < n ∧ n < j ∧ H.X.ev x = .own t (t,m) 2 (.asyncWait (.tc b)) ∧
    H.X.ev y = .own t (t,n) 0 (.fence .tcBefore)

def Held (H : History k d) (t : Thread k) (i j : Nat) (b : Bool) (s : Stage) : Prop :=
  s = .waiting b ∨
  (∃ m x, i < m ∧ m < j ∧ H.X.ev x = .own t (t,m) 2 (.asyncWait (.tc b)) ∧ s ≠ .clean) ∨
  Done H t i j b

theorem Held.step (old : Held H t i j b s) (lt : i < j) (hr : (H.runs t)[j]? = some r)
    (here : H.Here t j) (good : r.fails = false) (rule : Rule t.1 n s r m u) :
    Held H t i (j+1) b u := by
  rcases old with eq|⟨p,x,lo,hi,wait,ne⟩|⟨l,z,x,y,lo,mid,hi,wait,fence⟩
  · rcases rule.wait good b eq with stay|⟨new,h⟩
    · exact .inl (stay.trans eq)
    obtain ⟨x,hx⟩ := here j le_rfl (p := 2) (q := 0) (z := .asyncWait (.tc b))
      (by rw [own_at hr,h]; rfl)
    exact .inr (.inl ⟨j,x,lt,by omega,hx,by rw [new]; nofun⟩)
  · by_cases eq : u = .clean
    · obtain ⟨y,hy⟩ := here j le_rfl (p := 0) (q := 0) (z := .fence .tcBefore)
        (by rw [own_at hr,rule.fence good ne eq]; rfl)
      exact .inr (.inr ⟨p,j,x,y,lo,hi,by omega,wait,hy⟩)
    exact .inr (.inl ⟨p,x,lo,by omega,wait,eq⟩)
  · exact .inr (.inr ⟨l,z,x,y,lo,mid,by omega,wait,fence⟩)

structure Scan (H : History k d) (t : Thread k) (l j n : Nat) (s : Stage) : Prop where
  count : Named.turn (H.runs t) t.1 .all j + n = l
  seen : ∀ {i r b}, i < j → (H.runs t)[i]? = some r → Issued r b → Held H t i j b s

theorem Scan.advance (old : Scan H t l j n s) (hr : (H.runs t)[j]? = some r)
    (here : H.Here t j) (good : r.fails = false) (rule : Rule t.1 n s r m u) :
    Scan H t l (j+1) m u := by
  constructor
  · by_cases mark : ∃ x y, Named.Mark t.1 .all r x y
    · obtain ⟨x,y,mark⟩ := mark
      rw [Named.turn_succ hr mark,← old.count,(rule.last _ _ mark).1]
      omega
    have no : ∀ x y, ¬ Named.Mark t.1 .all r x y := fun x y h => mark ⟨x,y,h⟩
    rw [Named.no_turn hr no,← rule.same no good]
    exact old.count
  · intro i x b hi hx is
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact (old.seen lt hx is).step lt hr here good rule
    obtain rfl := Option.some.inj (hx.symm.trans hr)
    exact .inl (rule.issue b is).2

theorem Scan.patch (old : Scan H t l j n s)
    (check : Checks t.1 n s q)
    (path : (Tree.plan (env k d t)).Path m q rs ts z last)
    (hits : ∀ a r, rs[a]? = some r → (H.runs t)[j+a]? = some r ∧ H.Here t (j+a)) :
    ∃ n s, Scan H t l (j+rs.length) n s ∧ Checks t.1 n s last := by
  induction path generalizing j n s with
  | nil => exact ⟨_,_,old,check⟩
  | skip h _ _ => cases h
  | @does m q r tag _ _ rs _ _ _ hd _ ih =>
    obtain ⟨hr,here⟩ := hits 0 r rfl
    have tail : ∀ a r, rs[a]? = some r →
        (H.runs t)[j+1+a]? = some r ∧ H.Here t (j+1+a) := by
      intro a r h
      rw [show j+1+a = j+(a+1) by omega]
      exact hits (a+1) r h
    rw [List.length_cons,show j+(rs.length+1) = j+1+rs.length by omega]
    cases tag with
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := hd
      exact ih (old.advance hr here rfl (.idle .empty)) check tail
    | some x =>
      obtain ⟨_,_,rfl,node,good,rfl,rfl⟩ := hd
      obtain rfl := node.2.2.1.symm
      cases check with
      | step _ rule more =>
        exact ih (old.advance hr here good.1 (rule _ _ _ _ node.2.2.2)) (more _ _) tail

end Lachesis.SparseAttention.Grant
#print axioms Lachesis.SparseAttention.Grant.Scan.patch
