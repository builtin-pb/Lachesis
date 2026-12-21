import Proofs.Kit.Realizable.Front.PollForms

/-!
# The loop reader's semantic guarantee

The instruction preceding a numeric exit is a load or an atomic CAS
from the table. On a CAS loop the recognizer's last guard ensures that
the first attempt writes back all the bits the exit can test.
-/

namespace Lachesis.Realizable.Reader

open Front Layout

def Stable (k : Nat) (xs : List (Src Reg)) (t : Cmp) (sg : Bool) (x : Src Reg) (rep : Bool) : Prop :=
  ∀ (env : Env Reg Loc) (s : TState Reg) ys b c n, xs.mapM (s.val env) = some ys →
    ys.map (· % 2 ^ (8 * k)) = [b,c] → s.val env x = some n →
    b = c ∨ (Cond.cmp t (8 * k) sg n rep).eval (.num b) = some true

/-- Relocation and loop recognition preserve the original operand facts.
A recognized loop additionally carries the guarantee of its recognizer. -/
def Checked : Instr Reg → Prop
  | .spin _ w k .. => w ≠ .sp .tmem ∧ 0 < k
  | .casSpin _ w k _ _ xs t sg x _ rep =>
    w ≠ .sp .tmem ∧ (k = 4 ∨ k = 8) ∧ Stable k xs t sg x rep
  | i => Raw i

theorem Raw.checked {i : Instr Reg} (h : Raw i) : Checked i := by
  cases i <;> first | exact h | exact False.elim h

private theorem cas_raw {sem w k op d a xs} (h : Raw (.atom sem w k op d a xs))
    (he : op = .cas) : w ≠ .sp .tmem ∧ (k = 4 ∨ k = 8) := by
  subst op
  exact h

def Good (code : Array Stm) := ∀ s ∈ code, Output s.2

/-- The three cases of the loop recognizer, after reading the operands. -/
theorem still {b c x k : Nat} {t : Cmp} {sg rep : Bool}
    (h : b = c ∨ (Cond.cmp t (8 * k) sg x rep).eval (.num b) = some true ∨
      (b = x ∧ (Cond.cmp t (8 * k) sg 0 rep).eval (.num 0) = some true)) :
    b % 2 ^ (8 * k) = c % 2 ^ (8 * k) ∨
      (Cond.cmp t (8 * k) sg x rep).eval (.num (b % 2 ^ (8 * k))) = some true := by
  rcases h with rfl | h | ⟨rfl,h⟩
  · exact .inl rfl
  · right
    simpa [Cond.eval,Cmp.on,toInt] using h
  · right
    cases t <;> cases sg <;> simp_all [Cond.eval,Cmp.on,Cmp.test,toInt]

private theorem stable_pair {k t sg rep} {a z x : Src Reg}
    (h : a = z ∨
      (∃ m v, a = .imm m ∧ x = .imm v ∧ (Cond.cmp t (8*k) sg v rep).eval (.num m) = some true) ∨
      (a = x ∧ (Cond.cmp t (8*k) sg 0 rep).eval (.num 0) = some true)) :
    Stable k [a,z] t sg x rep := by
  intro env s ys b c n hs hb hx
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at hs
  obtain ⟨u,hu,us,⟨v,hv,_,rfl,rfl⟩,rfl⟩ := hs
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hb
  obtain ⟨rfl,rfl⟩ := hb
  apply still
  rcases h with rfl | ⟨m,y,rfl,rfl,he⟩ | ⟨rfl,he⟩
  · exact .inl (Option.some.inj (hu.symm.trans hv))
  · obtain rfl := Option.some.inj (show some m = some u from hu)
    obtain rfl := Option.some.inj (show some y = some n from hx)
    exact .inr (.inl he)
  · exact .inr (.inr ⟨Option.some.inj (hu.symm.trans hx),he⟩)

/-- Register-only lines, whether hoisted before the loop or already in
its preamble, cannot be polls. -/
private theorem hoisted {xs : List (Instr Reg)} (h : xs.all (regLine · |>.isSome)) :
    ∀ i ∈ xs, Checked i := by
  intro i hi
  have he := List.all_eq_true.mp h i hi
  cases i <;> first | exact True.intro | cases he

private theorem good_tail {is hs : List (Instr Reg)} {i : Instr Reg} {n k : Nat}
    (h : (pure (some (hs ++ [i],n)) : Except String _) = .ok (some (is,k)))
    (pre : ∀ x ∈ hs, Checked x) (last : Checked i) : ∀ x ∈ is, Checked x := by
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (pure_ok.mp h))
  intro j hj
  rcases List.mem_append.mp hj with hj | hj
  · exact pre j hj
  · exact List.mem_singleton.mp hj ▸ last

set_option maxHeartbeats 1000000 in
theorem loop_ok {code : Array Stm} {lbl labelled s is k} (good : Good code)
    (h : loopAt code lbl labelled s = .ok (some (is,k))) : ∀ i ∈ is, Checked i := by
  unfold loopAt at h
  extract_lets +onlyGivenNames at? lines? run ls pre pp post pb back poll at h
  have read {q g o} (he : at? q = some (g,o)) : Output o := by
    unfold at? at he
    split at he
    · cases he
    · exact good _ (Array.mem_of_getElem? he)
  have hoist (qs : List Nat) : ∀ i ∈ ls qs, Checked i := by
    intro i hi
    obtain ⟨xs,mem,hi⟩ := List.mem_flatten.mp hi
    obtain ⟨q,_,hx⟩ := List.mem_filterMap.mp mem
    unfold lines? at hx
    split at hx <;> try split at hx
    all_goals cases hx
    exact hoisted (by assumption) i hi
  have source {qs i d xs} (hp : poll = some (qs,i,d,xs)) : (∀ x ∈ qs, Checked x) ∧
      Raw i ∧ (match (generalizing := false) i with | .atom _ _ _ op .. => op = .cas | _ => True) := by
    unfold poll at hp
    split at hp
    · split at hp
      · cases hp; exact ⟨hoisted (by assumption),trivial,trivial⟩
      · cases hp
    · rename_i he
      cases hp
      exact ⟨by simp,read he _ (.head _),trivial⟩
    · rename_i he
      cases hp
      exact ⟨by simp,read he _ (.head _),rfl⟩
    · cases hp
  split at h
  swap
  · cases h
  rename_i p rep nb qs pi d reads he
  have hp := source (Prod.mk.inj he).2
  extract_lets +onlyGivenNames pr rwl rw iter ws at h
  split at h
  have h := skip_if h (fun e => by cases e)
  extract_lets +onlyGivenNames isWait at h
  split at h
  split at h
  swap
  · cases h
  extract_lets -underBinder +onlyGivenNames hs n test at h
  have lines : ∀ x ∈ hs, Checked x := by
    intro x hx
    simp only [hs,List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hoist _ x hx
    · exact hp.1 x hx
    · exact hoist _ x hx
  replace hp := hp.2
  split at h
  · obtain ⟨⟨_,_,_⟩,_,h⟩ := bind_ok.mp h
    exact good_tail h lines hp.1
  · obtain ⟨hp,he⟩ := hp
    have hp := cas_raw hp he
    obtain ⟨⟨t,sg,x⟩,_,h⟩ := bind_ok.mp h
    try dsimp -zeta only at h
    extract_lets -underBinder +onlyGivenNames exits same cont at h
    split at h
    · cases h
    rename_i stable
    refine good_tail h lines ⟨hp.1,hp.2,?_⟩
    unfold same at stable
    apply stable_pair
    unfold exits at stable
    simp only [Bool.not_eq_true',Bool.not_eq_false,Bool.or_eq_true,beq_iff_eq] at stable
    rcases stable with eq | alt
    · exact .inl eq
    right
    split at alt
    · exact .inl ⟨_,_,rfl,rfl,by simpa using alt⟩
    · exact .inr (by simpa using alt)
  · have h := skip_if h (fun e => by cases e)
    exact good_tail h lines trivial
  · cases h

end Lachesis.Realizable.Reader
