import Kernels.SparseAttention.GuideOffers

/-! # Every performed prefix stays on the plan -/

namespace Lachesis.SparseAttention.History
open Front Warp CLC

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j m n p q lo : Nat} {r : Rec} {cs : List Call} {tree last : Tree}
    {rs : List Rec} {ts : List (Option Tree.Item)}

theorem Guide.follow
    (path : (Tree.plan (env k d t)).Path m tree rs ts n last)
    (g : H.Guide t lo m p (cs.drop m) tree)
    (le : lo ≤ i) (taken : ((H.runs t).take i).countP (receipt t.1) = p)
    (past : H.Past t (i+rs.length))
    (read : ∀ (j : Nat) r, rs[j]? = some r → (H.runs t)[i+j]? = some r) :
    ∃ l ≤ i+rs.length, H.Guide t l n
      (((H.runs t).take (i+rs.length)).countP (receipt t.1)) (cs.drop n) last := by
  induction path generalizing i lo p with
  | nil => exact ⟨lo,le,taken.symm ▸ g⟩
  | skip h _ _ => cases h
  | @does m tree r tg f next rs ts n last h _ ih =>
    have hr := read 0 r rfl
    have after : ∀ j y, rs[j]? = some y → (H.runs t)[i+1+j]? = some y := by
      intro j y he
      rw [show i+1+j = i+(j+1) by omega]
      exact read (j+1) _ he
    have size : i+(r::rs).length = i+1+rs.length := by simp; omega
    rw [size] at past ⊢
    have here : H.Here t i := past i (by omega)
    cases tg with
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ih g (by omega) ((receipt_step hr).trans taken) past after
    | some x =>
      obtain ⟨a,child,rfl,node,good,rfl,rfl⟩ := h
      obtain rfl := node.2.2.1.symm
      have st : H.AtStep t lo m p a i x := ⟨le,past.mono (by omega),taken,hr,node⟩
      have tail := (g.ask st).2.2.2 here good
      rw [List.drop_drop] at tail
      exact ih tail le_rfl st.advance past after

theorem Script.check (script : H.Script t cs)
    (path : (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1)) rs ts n last)
    (read : ∀ (j : Nat) r, rs[j]? = some r → (H.runs t)[j]? = some r)
    (hr : (H.runs t)[rs.length]? = some r) (here : H.Here t rs.length)
    {a : Action} {next : Told → Pick → Tree} {x : Tree.Item}
    (atNode : last = .ask a next) (node : x.AtNode n a r) : x.Good := by
  subst last
  obtain rfl := node.2.2.1.symm
  obtain ⟨l,le,g⟩ := Guide.follow (i := 0) (cs := cs) path (script t rfl rfl) le_rfl
    (by simp) (by simpa using (here.past.mono (Nat.le_succ rs.length))) (by simpa using read)
  rw [Nat.zero_add] at le g
  have st : H.AtStep t l n _ a rs.length x := ⟨le,here.past.mono (by omega),rfl,hr,node⟩
  exact (g.ask st).2.2.1 here fun _ => by rw [show (cs.drop n).head? = cs[n]? by simp]; exact @Script.offers _ _ _ _ _ script n

theorem Script.walk (script : H.Script t cs)
    (full : H.Past t (H.runs t).length) {z : TState Nat}
    (issued : Issues (env k d t) (env k d t).start (H.runs t) z) :
    ∃ ts n last, (H.runs t).length ≤ 37975*(tasks k H.runs t.1).length+230 ∧
      (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1)) (H.runs t) ts n last ∧
      Run (env k d t) (env k d t).start (H.runs t) z ∧
      ((∃ y w, Valid (env k d t) z y w) ∨ last = .done ∧ Exited (env k d t) z) := by
  obtain ⟨pre,post,ts,n,last,eq,lim,path,h⟩ := Tree.walk
    (Walk.kernel H.setup (H.setup.tasks_jobs H.issued.2.2 t.1)
      (H.setup.tasks_bound H.issued.2.2 t.1)) issued
  rcases h with ⟨rfl,run,stop⟩|⟨_,r,tail,tag,rfl,a,child,x,at_,_,node,bad⟩
  · rw [List.append_nil] at eq
    rw [eq]; exact ⟨_,_,_,lim,path,run,stop⟩
  · exfalso
    apply bad
    refine Script.check script path ?_ ?_ (full _ ?_) at_ node
    · intro j y hj
      rw [eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
      exact hj
    · rw [eq,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
    · rw [eq,List.length_append,List.length_cons]; omega

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.Script.walk
