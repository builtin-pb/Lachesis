import Kernels.GatedDelta.JournalOfWalks

/-! # What every event of a history is

Each event stands at an action of its thread's path. It is an ordinary
access of the buffers or of the host, a word of the protocol, or one of
the few accesses that synchronize the block otherwise. -/

namespace Lachesis.GatedDelta
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded}

namespace Paths
variable {P : Paths k d} {H : History k d} {h : ∀ t, P.Halt H t} {bs : Nat → Nat → List Beat}

namespace Ledger
variable (L : Ledger h bs) {t u : Thread k} {i i' : Nat} {x y : Tree.Item}

/-- The meeting `b`, which does more than meet, at record `i`. -/
structure Special (t : Thread k) (i : Nat) (x : Tree.Item) (b : Beat) : Prop where
  now : (L.due t i).beats = b :: (L.due t (i+1)).beats
  kind : b ≠ .meet ∧ ∀ o, b ≠ .op o
  tick : x.act.tick = none
  one : x.act.meets = 1
  recd : ∃ (pc arg : Nat) (v : Pick), b.chosen t x.told v ∧ x.recd = ⟨Tree.met t x.m pc arg false x.told ++ b.tail t x.m x.told v, []⟩

inductive Kind (t : Thread k) (i : Nat) (x : Tree.Item) (e : H.E) : Prop
  /-- An ordinary access, or no access. -/
  | own {p : Nat} {y : Ev Loc} (ev : H.X.ev e = .own t (t, i) p y) (is : Mild t y)
  | unit {s : H.E} {b : Access Loc H.E .unit} {y : Ev Loc} (ev : H.X.ev e = .unit s b) (from_ : H.X.ev s = .own t (t, i) 0 y) (is : mild b.op = true ∧ Aside t b.op b.fp)
  | meet {p : Nat} {y : Ev Loc} (ev : H.X.ev e = .own t (t, i) p y) (is : Beat.Own t y)
  | tail {b : Beat} {p : Nat} {y : Ev Loc} (is : L.Special t i x b) (ev : H.X.ev e = .own t (t, i) (p+2) y)
      (at_ : ∃ (j : Nat) (v : Pick), ((b.tail t x.m x.told v)[p]?).bind (·[j]?) = some y ∧ b.chosen t x.told v ∧ Protocol.name H e = .own t i (p+2) j)
  | handle {v : Val} (who : wp t ≤ 8 ∨ wp t = 10) (past : .bar .alloc ∉ (L.due t i).beats) (start : (L.due t i).seeds = none)
      (ev : H.X.ev e = .own t (t, i) 0 (.acc ⟨GatedDelta.handle t.1, .read .weak .ret v⟩))
  | seed {w : MbWord} (mem : w ∈ seeds) (ev : H.X.ev e = .own t (t, i) 0 (.acc ⟨mb t.1 w.off, .fresh w.initial⟩))
  | test {y : MbWord} {m : Nat} (tick : x.act.tick = some (.wait y m)) (name : Protocol.name H e = .own t i 0 0)
  | mark {op : MbOp} (tick : x.act.tick = some op) (name : Protocol.name H e = Protocol.position t i op)

theorem At.special (hx : L.At t i x) (one : x.act.meets = 1) : (∃ b, L.Special t i x b) ∨
    ∃ bs', (L.due t i).beats = .meet :: bs' ∧ (L.due t (i+1)).beats = bs' ∧ x.act.Meets t .meet := by
  have D := hx.does
  have K := hx.keeps
  have full : ∀ {b : Beat} {pc arg : Nat} {o : Bool} {v : Pick}, x.recd = Tree.meetRecord t x.m pc arg false o (b.tail t x.m x.told v) true x.told →
      x.recd = ⟨Tree.met t x.m pc arg false x.told ++ b.tail t x.m x.told v, []⟩ := fun {b pc arg o v} e => by
    obtain ⟨_, -, D⟩ := D
    rw [e, Tree.meetRecord] at D ⊢
    split
    · rfl
    · next no =>
      rw [ite_eq_right no] at D
      rcases D with ⟨D, -⟩ | ⟨x, D, -⟩
      · simp [StepOut.fails] at D
      · simp at D
  generalize ha : x.act = a at D K one
  generalize hs : L.due t i = s, hs' : L.due t (i+1) = s' at K
  cases K with
  | quiet q => rw [q.2.1] at one; cases one
  | fence | init | wait | handle => cases one
  | arrive g _ _ _ => rw [g.2.1] at one; cases one
  | @meet _ _ _ _ _ b g =>
    by_cases hb : b = .meet
    · subst hb; exact .inr ⟨_, rfl, rfl, g⟩
    · have go : ∃ (pc arg : Nat) (ok : Offers → Bool), ∀ {m u r}, a.Does m u r → ∃ v, b.chosen t u v ∧
          r = Tree.meetRecord t m pc arg false (ok u.ins) (b.tail t m u v) true u := by
        have := g.shape
        cases b <;> first | exact absurd rfl hb | exact this.elim | exact this
      obtain ⟨pc, arg, ok, go⟩ := go
      obtain ⟨v, c, e⟩ := go D
      exact .inl ⟨b, by rw [hs, hs'], ⟨hb, fun o ho => by subst ho; exact g.shape⟩, by rw [ha, g.tick], by rw [ha, g.one], pc, arg, v, c, full e⟩
  | start =>
    obtain ⟨p, e, -⟩ := id D
    exact .inl ⟨.bar .start, by rw [hs, hs'], ⟨by simp, by simp⟩, by rw [ha]; rfl, by rw [ha]; rfl, 356, 0, p, trivial, full (b := .bar .start) (v := p) e⟩

theorem kind {e : H.E} (hi : ¬H.X.IsInit e) : ∃ t i x, L.At t i x ∧ L.Kind t i x e := by
  have mem {α : Type} {xs : List (List α)} {p j : Nat} {e : α} (h : (xs[p]?).bind (·[j]?) = some e) : e ∈ xs.flatten := by
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact List.mem_flatten.2 ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩
  cases he : H.X.ev e with
  | init l v => exact (hi ⟨l, v, he⟩).elim
  | own t q p y =>
    obtain ⟨i, j, x, rfl, hx, hy, hn⟩ := L.own he
    refine ⟨t, i, x, hx, ?_⟩
    by_cases one : x.act.meets = 1
    · rcases hx.special L one with ⟨b, sp⟩ | ⟨bs', -, -, g⟩
      · obtain ⟨pc, arg, v, c, e⟩ := sp.recd
        by_cases lt : p < 2
        · have own {y} (hy : ((Tree.met t x.m pc arg false x.told)[p]?).bind (·[j]?) = some y) : Beat.Own t y := by
            rcases p with _ | _ | p
            · rcases j with _ | _ | j <;> simp [Tree.met] at hy <;> subst hy
              · exact ⟨_, .inl ⟨_, _, rfl⟩⟩
              · exact ⟨_, .inr (.inl ⟨_, _, rfl⟩)⟩
            · rcases j with _ | j <;> simp [Tree.met] at hy
              subst hy; exact ⟨_, .inr (.inr ⟨_, _, rfl⟩)⟩
            · omega
          refine .meet he (own ?_)
          rw [e] at hy
          simpa only [List.getElem?_append_left (show p < (Tree.met t x.m pc arg false x.told).length from lt)] using hy
        · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.1 lt)
          refine .tail sp he ⟨j, v, ?_, c, hn⟩
          rw [e] at hy
          simpa only [List.getElem?_append_right (show (Tree.met t x.m pc arg false x.told).length ≤ p+2 from Nat.le_add_left ..), show p + 2 - (Tree.met t x.m pc arg false x.told).length = p from rfl] using hy
      · rcases g.clean hx.does hy with c | ⟨⟨i', lt, s, v, hw⟩, ⟨i'', o, hm⟩, c⟩
        · exact c.elim (.meet he) (.own he)
        · exact (c (L.heard hx he lt hw hm)).elim (.meet he) (.own he)
    have D := hx.does
    have K := hx.keeps
    generalize hs : L.due t i = s, hs' : L.due t (i+1) = s' at K
    generalize ha : x.act = a at D K one
    cases K with
    | quiet q => exact .own he ((q.2.2 D).1 _ (mem hy))
    | fence =>
      obtain ⟨_, e, -⟩ := D
      rw [show x.recd = _ from e] at hy
      have := mem hy; simp at this; subst this; exact .own he trivial
    | meet g => exact (one g.one).elim
    | start => exact (one rfl).elim
    | init g =>
      obtain ⟨_, e, -⟩ := D
      rw [show x.recd = _ from e] at hy
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ y = _ := alone (by simp) hy (n' := 0) (j' := 0) rfl
      have low {w : MbWord} {ws : List MbWord} (hs : (L.due t i).seeds = some (w :: ws)) : w ∈ seeds := by
        obtain ⟨ws', e3, -⟩ := L.span he (i := 0) (Nat.zero_le _) le_rfl
        have : w ∈ L.left t 0 := by rw [e3, left, hs]; exact List.mem_append_right _ (.head _)
        rw [left, L.first] at this
        revert this; dsimp only; split <;> simp
      exact .seed (low (by rw [hs])) he
    | handle who past start =>
      obtain ⟨_, e, -⟩ := D
      rw [show x.recd = _ from e] at hy
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ y = _ := alone (by simp) hy (n' := 0) (j' := 0) rfl
      exact .handle who (by rw [hs]; exact past) (by rw [hs]; exact start) he
    | wait =>
      obtain ⟨_, e, -⟩ := D
      rw [show x.recd = _ from e] at hy
      rcases p with _ | _ | p <;> rcases j with _ | j <;> simp at hy
      · exact .test (by rw [ha]) hn
      · exact .mark (op := .wait _ _) (by rw [ha]) hn
    | arrive g _ _ _ =>
      have G := g.2.2 D
      split at G
      · next hsig =>
        obtain ⟨_, e⟩ := G
        rw [e] at hy
        rcases p with _ | p <;> rcases j with _ | j <;> simp at hy
        exact .mark (by rw [ha]; exact g.1) (by rw [hn, Protocol.position, hsig])
      · obtain ⟨_, _, e, -⟩ := G
        rw [e] at hy
        have := mem hy; simp at this; subst this; exact .own he trivial
  | unit s b =>
    obtain ⟨t, i, u, j, x, b', y, hx, hy, hb, hc, hn⟩ := L.unit he
    refine ⟨t, i, x, hx, ?_⟩
    have go (q : Quiet t b') : L.Kind t i x e := by
      obtain ⟨fp, op⟩ := b
      obtain ⟨fp', op'⟩ := b'
      obtain ⟨rfl, e2⟩ := Access.mk.inj hc
      refine .unit he hy ?_
      obtain ⟨q1, q2⟩ := q
      have same {R S T : Type} {f : R → T} {g : S → T} {o : _root_.Lachesis.Op R .unit} {o' : _root_.Lachesis.Op S .unit} (e : o.mapR f = o'.mapR g) :
          mild o = mild o' ∧ o.writes = o'.writes ∧ o.reads = o'.reads ∧ boxed o = boxed o' := by
        have r {R T : Type} (f : R → T) (o : _root_.Lachesis.Op R .unit) : mild (o.mapR f) = mild o ∧ (o.mapR f).writes = o.writes ∧ (o.mapR f).reads = o.reads ∧ boxed (o.mapR f) = boxed o := by
          cases o with
          | read s u v => cases s <;> cases u <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | (rename_i a; cases a <;> exact ⟨rfl, rfl, rfl, rfl⟩)
          | write s n => cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩
          | copy => exact ⟨rfl, rfl, rfl, rfl⟩
          | rmw s u b v => 
            refine ⟨?_, rfl, rfl, rfl⟩
            unfold mild _root_.Lachesis.Op.mapR
            cases s <;> cases b <;> rfl
        exact ⟨(r f o).1.symm.trans ((congrArg _ e).trans (r g o').1), (r f o).2.1.symm.trans ((congrArg _ e).trans (r g o').2.1), (r f o).2.2.1.symm.trans ((congrArg _ e).trans (r g o').2.2.1), (r f o).2.2.2.symm.trans ((congrArg _ e).trans (r g o').2.2.2)⟩
      obtain ⟨h1, h2, h3, h4⟩ := same e2
      dsimp only at q1 q2 ⊢
      exact ⟨h1.trans q1, q2.congr h2.symm h3.symm h4.symm⟩
    have D := hx.does
    have K := hx.keeps
    generalize hs : L.due t i = s, hs' : L.due t (i+1) = s' at K
    generalize ha : x.act = a at D K
    cases K with
    | quiet q => exact go ((q.2.2 D).2 _ (mem hb))
    | fence | init | wait | handle => obtain ⟨_, e, -⟩ := D; rw [show x.recd = _ from e] at hb; simp at hb
    | meet g => exact go (g.unit D _ (mem hb))
    | start => obtain ⟨_, e, -⟩ := D; rw [show x.recd = _ from e, Tree.meetRecord] at hb; split at hb <;> simp at hb
    | arrive g _ _ _ =>
      have G := g.2.2 D
      split at G
      · obtain ⟨_, e⟩ := G; rw [e] at hb; simp at hb
      · next hsig =>
        obtain ⟨_, _, -, -, -, h3⟩ := G
        rcases h3 _ _ _ hb with ⟨rfl, rfl⟩ | c
        · exact .mark (by rw [ha]; exact g.1) (by rw [hn, Protocol.position, hsig])
        · exact go c

end Ledger
end Paths
end Lachesis.GatedDelta
