import Kernels.GatedDelta.HangBar

/-! # The Tensor Memory is there when it is asked for

One lane of the block takes the Tensor Memory, before anything has been
taken, and then tells its warp. -/

namespace Lachesis.GatedDelta
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded} {P : Paths k d} {bs : Nat → Nat → List Beat}

/-- What the block's own part of the Tensor Memory is taken, held and freed by. -/
def Beat.tmem : Beat → Bool
  | .take | .give | .free => true
  | _ => false

/-- What the lane does then to the word that counts the Tensor Memory, `n` being the unit it chose. -/
def Beat.grab (n : Nat) : Beat → Upd
  | .take => .alloc n 16
  | .give => .relinquish 0
  | _ => .dealloc 0 0 16
def Beat.asks : Beat → Option (Use .thread)
  | .take => some (.wait (.room 16))
  | _ => none

/-- One warp has the Tensor Memory, and takes it first. -/
def Takes (bs : Nat → Nat → List Beat) : Prop := ∀ c, ∃ pre rest, bs c 4 = pre ++ .take :: rest ∧ (∀ b ∈ pre, b.tmem = false) ∧ .take ∉ rest ∧
  ∀ w ≠ 4, ∀ b ∈ bs c w, b.tmem = false

/-- An element that is once in a list has one place there. -/
theorem one_place {α : Type} {a : α} {p q r s : List α} (e : p ++ a :: r = q ++ a :: s) (h : a ∉ q) (h' : a ∉ s) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q => simp at e; exact absurd (e.1 ▸ .head _) h
  | cons c p ih =>
    cases q with
    | nil => simp at e; exact absurd (e.2 ▸ by simp) h'
    | cons b q =>
      simp only [List.cons_append, List.cons.injEq] at e
      rw [e.1, ih e.2 fun m => h (.tail _ m)]

namespace Stall
variable {S : Stall k d} {h : ∀ t, P.Halt S.H t} {L : Paths.Ledger h bs} {t u : Thread k} {x : Tree.Item} {p j : Nat} {y : Access Loc Empty .thread} {b : S.E}

/-- Nothing that the thread does at the wait or behind it is done, if the wait is alone at its stage. -/
theorem Stuck.none_past (s : Stuck L t x p j y b) (one : x.recd.own[p]? = some [.acc y]) {e : S.H.E} {q : Nat} {z : Ev Loc} (he : S.H.X.ev e = .own t (t, (h t).pre.length) q z) : q < p := by
  by_contra le
  have : ∃ a : S.H.E, S.H.X.ev a = .own t (t, (h t).pre.length) p (.acc y) := by
    rcases Nat.lt_or_eq_of_le (Nat.not_lt.1 le) with lt | rfl
    · exact S.H.earlier he (.inr ⟨rfl, lt⟩) (n := p) (j := 0) (by rw [ownAt, s.at_.runs, Option.bind_some, one]; rfl)
    · obtain ⟨i, j', e', hj⟩ := S.H.own he
      obtain rfl := (Prod.mk.inj e').2
      rw [ownAt, s.at_.runs, Option.bind_some, one] at hj
      cases j' <;> simp at hj
      exact ⟨e, hj ▸ he⟩
  obtain ⟨a, ha⟩ := this
  obtain ⟨name, inj, -, hn, -⟩ := id S.ex.upTo
  have go {a : S.E} (ha : S.G.ev a = .own t (t, (h t).pre.length) p (.acc y)) : name a = .own t (h t).pre.length p 0 := by
    obtain ⟨i', j', e', hj, hy⟩ := Prog.own_name hn ha
    obtain rfl := (Prod.mk.inj e').2
    rw [ownAt, show S.runs t = S.H.runs t from rfl, s.at_.runs, Option.bind_some, one] at hy
    cases j' with
    | zero => exact hj
    | succ => simp at hy
  exact s.waits.1 (inj ((go (S.ev_iff.1 ha)).trans (go s.ev).symm) ▸ a.2)

/-- What touches the word that counts the Tensor Memory. -/
theorem at_alloc {H : History k d} {h : ∀ t, P.Halt H t} (L : Paths.Ledger h bs) {e : H.E} {c : Nat} (hl : H.X.In e (.alloc c 1)) (hi : ¬H.X.IsInit e) :
    ∃ t i x b n v, (t.1 : Nat) = c ∧ ln t = 0 ∧ L.At t i x ∧ L.Special t i x b ∧ b.tmem = true ∧
      H.X.ev e = .own t (t, i) 2 (.acc ⟨[.alloc c 1], .rmw .weak (b.grab n) b.asks v⟩) ∧ Protocol.name H e = .own t i 2 0 ∧
      (b = .take → (Cond.room 16).eval v = some true → v.fits n 16) := by
  obtain ⟨t, i, x, hx, K⟩ := L.kind hi
  have no {c' o : Nat} (h : Loc.alloc c 1 ∈ mb c' o) : False := by obtain ⟨_, _, h⟩ := mb_mem.1 h; cases h
  cases K with
  | own ev is =>
    rename_i y
    rw [Exec.In, Exec.fp, ev] at hl
    cases y with
    | acc => exact (is.2.calm hl nofun).elim
    | meet => exact is.elim
    | _ => simp [Ev.fp] at hl
  | unit ev from_ is => rw [Exec.In, Exec.fp, ev] at hl; exact (is.2.calm hl nofun).elim
  | meet ev is =>
    rw [Exec.In, Exec.fp, ev] at hl
    obtain ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := is <;> simp [Ev.fp] at hl
  | handle _ _ _ ev => rw [Exec.In, Exec.fp, ev] at hl; obtain ⟨_, -, e⟩ := List.mem_map.1 hl; cases e
  | seed _ ev => rw [Exec.In, Exec.fp, ev] at hl; exact (no hl).elim
  | test tick hn => obtain ⟨_, ev⟩ := (hx.record tick).test hn; rw [Exec.In, Exec.fp, ev] at hl; exact (no hl).elim
  | mark tick hn => rw [Exec.In, Paths.Ledger.fp_mark (hx.record tick) hn] at hl; exact (no hl).elim
  | @tail b p y is ev at_ =>
    obtain ⟨j, v, hy, ok, hn⟩ := at_
    rw [Exec.In, Exec.fp, ev] at hl
    have mem := staged hy
    cases b with
    | take =>
      simp only [Beat.tail, Tree.allocTail] at mem hy
      split at mem <;> rename_i h0 <;> simp at mem
      · rw [ite_eq_left h0] at hy
        rcases p with _ | _ | _ | _ | _ | p <;> rcases j with _ | j <;> simp at hy <;> subst hy
        · simp [Ev.fp] at hl; subst hl
          exact ⟨t, i, x, .take, v.num 0, _, rfl, h0, hx, is, rfl, ev, hn, fun _ e => (ok h0).2 e⟩
        · simp only [Ev.fp] at hl; obtain ⟨_, _, _, _, e⟩ := mem_rectangle.1 hl; cases e
        · obtain ⟨_, -, e⟩ := List.mem_map.1 hl; cases e
        · simp [Ev.fp] at hl
        · simp [Ev.fp] at hl
      · subst mem; simp [Ev.fp] at hl
    | free =>
      simp only [Beat.tail] at mem hy
      split at mem <;> rename_i h0 <;> simp at mem
      rw [ite_eq_left h0] at hy
      rcases p with _ | p <;> rcases j with _ | _ | j <;> simp at hy <;> subst hy
      · simp [Ev.fp] at hl; subst hl; exact ⟨t, i, x, .free, 0, _, rfl, h0, hx, is, rfl, ev, hn, nofun⟩
      · simp only [Ev.fp] at hl; obtain ⟨_, _, _, _, e⟩ := mem_rectangle.1 hl; cases e
    | give =>
      simp only [Beat.tail] at mem hy
      split at mem <;> rename_i h0 <;> simp at mem
      rw [ite_eq_left h0] at hy
      rcases p with _ | p <;> rcases j with _ | j <;> simp at hy
      subst hy; simp [Ev.fp] at hl; subst hl; exact ⟨t, i, x, .give, 0, _, rfl, h0, hx, is, rfl, ev, hn, nofun⟩
    | regs => simp [Beat.tail] at mem; subst mem; simp [Ev.fp] at hl
    | bar z => simp [Beat.tail, barEvs] at mem; rcases mem with rfl | rfl <;> simp [Ev.fp] at hl
    | _ => simp [Beat.tail] at mem

/-- The stages at which a lane takes the Tensor Memory. -/
theorem take_stages {H : History k d} {h : ∀ t, P.Halt H t} {L : Paths.Ledger h bs} {i : Nat} (sp : L.Special t i x .take) : ∃ (pc arg : Nat) (v : Pick),
    x.recd = ⟨Tree.met t x.m pc arg false x.told ++ Tree.allocTail t x.m x.told v (rectangle t.1 0 128 512), []⟩ ∧ (ln t = 0 → (32 * v.num 0) % 2^32 = 0 ∧ ((Cond.room 16).eval (x.told.own 2) = some true → (x.told.own 2).fits (v.num 0) 16)) := by
  obtain ⟨pc, arg, v, c, e⟩ := sp.recd; exact ⟨pc, arg, v, e, c⟩

theorem Stuck.room (takes : Takes bs) (s : Stuck L t x p j y b) (sp : L.Special t (h t).pre.length x .take) (zero : ln t = 0) : p ≠ 2 := by
  rintro rfl
  obtain ⟨pc, arg, v, e, -⟩ := take_stages sp
  have one : ∃ v' n, y = ⟨[.alloc t.1 1], .rmw .weak (.alloc n 16) (some (.wait (.room 16))) v'⟩ ∧ x.recd.own[2]? = some [.acc y] := by
    have own := s.own
    rw [e] at own ⊢
    simp only [Tree.allocTail, zero, ite_true] at own ⊢
    rcases j with _ | j <;> simp [Tree.met] at own
    exact ⟨_, _, own.symm, by simp [Tree.met]; exact own⟩
  obtain ⟨v', n, ey, one⟩ := one
  have w4 : wp t = 4 := by
    by_contra ne
    obtain ⟨_, _, -, -, -, no⟩ := takes t.1
    cases no _ ne .take ((rem_suffix L t).subset (show _ ∈ (L.due t _).beats by rw [sp.now]; exact .head _))
  have first {w : S.H.E} (hl : S.H.X.In w (.alloc t.1 1)) : S.H.X.IsInit w := by
    by_contra hi
    obtain ⟨u, i, x', b', _, _, hc, h0, hx, sp', tm, ev, -⟩ := at_alloc L hl hi
    obtain ⟨pre, rest, e, h1, h2, no⟩ := takes t.1
    have wu : wp u = 4 := by
      by_contra ne
      have := no _ ne b' (by
        rw [← show u.1.val = t.1.val from hc]
        have := (L.suffix (t := u) (Nat.zero_le i) hx.le).subset (show b' ∈ _ by rw [sp'.now]; exact .head _)
        rwa [L.first] at this)
      rw [this] at tm; cases tm
    obtain rfl : u = t := by
      refine Prod.ext (Fin.ext hc) (Fin.ext ?_)
      unfold wp at wu w4; unfold ln at h0 zero; omega
    rcases Nat.lt_or_eq_of_le hx.le with lt | rfl
    · obtain ⟨a1, s1⟩ := L.suffix (t := u) (show i+1 ≤ (h u).pre.length from lt) le_rfl
      obtain ⟨a2, s2⟩ := L.suffix (t := u) (Nat.zero_le i) hx.le
      rw [L.first, w4, e, sp'.now, ← s1, sp.now] at s2
      have := one_place (p := a2 ++ b' :: a1) (by simpa using s2) (fun m => by cases h1 _ m) h2
      rw [h1 b' (this ▸ by simp)] at tm; cases tm
    · exact absurd (s.none_past one ev) (by omega)
  subst ey
  refine AnswersLast.not_blocked ?_ (S.blocked _ s.waits)
  obtain ⟨z0, hz⟩ := S.H.initial (.alloc t.1 1)
  have ev := s.ev
  have only {w : S.H.E} (hl : S.H.X.In w (.alloc t.1 1)) : w = z0 := by
    obtain ⟨l, v, hw⟩ := first hl
    obtain rfl : Loc.alloc t.1 1 = l := by simpa [Exec.In, Exec.fp, hw] using hl
    exact S.H.graph.init_unique hw hz
  have hz' : S.X.ev z0 = .init (.alloc t.1 1) (.tmem [.init]) := hz
  have at_ {l : Loc} (hl : S.G.In b l) : l = .alloc t.1 1 := by simpa [Exec.In, Exec.fp, ev, Ev.fp] using hl
  refine ⟨.tmem [.init], rfl, ⟨z0, .alloc t.1 1, by simp [Exec.In, Exec.fp, ev, Ev.fp], by simp [Exec.Writes, hz'], by simp [Exec.In, Exec.fp, hz'], fun w hw hl co => ?_⟩, fun w l hl hw hwl _ => ?_,
    by simp [Exec.acc?, ev, Op.mapR, Op.withVal, Op.answers]; decide⟩
  · rw [only hl] at co; exact S.ok.wf.co_irrefl _ co
  · obtain rfl := at_ hl
    rw [only hwl]; simp [Exec.wv, hz']

/-- The Tensor Memory is given to whoever has most ahead and asks for it. -/
theorem Stuck.take (fin : ∀ t, (h t).last = .done ∨ (h t).post ≠ []) (takes : Takes bs) (s : Stuck L t x p j y b) (le : 2 ≤ p) (sp : L.Special t (h t).pre.length x .take) (most : Top L t) : False := by
  obtain ⟨pc, arg, v, e, -⟩ := take_stages sp
  have now : rem L t = .take :: (L.due t ((h t).pre.length+1)).beats := sp.now
  have last : ∃ q v', p = q ∧ y = ⟨[.meet t.1 (wp t) full x.m], .read .weak (.wait (.reached 33)) v'⟩ := by
    have own := s.own; have bl := s.blocks
    rw [e] at own
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' le
    by_cases zero : ln t = 0
    · have no := s.room takes sp zero
      simp only [Tree.allocTail, zero, ite_true] at own
      rcases p with _ | _ | _ | _ | _ | p <;> rcases j with _ | j <;> simp [Tree.met] at own no
      all_goals first
        | (subst own; simp [_root_.Lachesis.Op.blocks] at bl; done)
        | exact ⟨_, _, rfl, own.symm⟩
    · simp only [Tree.allocTail, zero, ite_false] at own
      rcases p with _ | p <;> rcases j with _ | j <;> simp [Tree.met] at own
      exact ⟨_, _, rfl, own.symm⟩
  obtain ⟨_, v', rfl, rfl⟩ := last
  have single : d.paired = false := by rw [S.setup.program]; rfl
  have same {u : Thread k} {i : Nat} {x' : Tree.Item} (hc : u.1 = t.1) (hw : wp u = wp t) (hx : L.At u i x') (e' : (L.due u i).beats = .take :: (L.due t ((h t).pre.length+1)).beats) : x'.m = x.m := by
    have h1 := hx.count; have h2 := s.at_.count
    unfold Due.meets at h1 h2
    rw [e', L.first] at h1; rw [show (L.due t _).beats = _ from now, L.first] at h2
    simp only [hc, hw] at h1; simp only at h2; omega
  have end_ (u : Thread k) (hc : u.1 = t.1) (hw : wp u = wp t) : .take :: (L.due t ((h t).pre.length+1)).beats <:+ bs u.1 (wp u) := by
    rw [hc, hw, ← now]; exact rem_suffix L t
  refine (Warp.answer (t := t) (m := x.m) (n := 33) (.unpaired single) S.issued S.ex S.hang S.sub S.ok s.ev (fun u hc hw _ => ?_) (.inr ⟨by rw [S.setup.peers t], ?_⟩)).not_blocked (S.blocked _ s.waits)
  · have hw : wp u = wp t := hw
    obtain ⟨i, x', a, q, s', v', hx, e', hq, ha⟩ := came fin (L := L) (t := u) (b := .take) rfl (end_ u hc hw) (by have := most u hc hw; rwa [now] at this)
    rw [same hc hw hx e', hc, hw] at ha
    exact ⟨a.1, _, _, _, _, a.2, hq, S.ev_iff.1 ha⟩
  · obtain ⟨u, hc, hw, zero⟩ := S.setup.seated t.1 (S.setup.wp_lt t) (l := 0) (by decide)
    obtain ⟨i, x', a, hx, e', ha⟩ : ∃ i x' a, L.At u i x' ∧ (L.due u i).beats = .take :: (L.due t ((h t).pre.length+1)).beats ∧
        ∃ v, S.H.X.ev a = .own u (u, i) 5 (.acc ⟨[.meet u.1 (wp u) full x'.m], .rmw .weak .rendezvousArrive none v⟩) := by
      have stage {i : Nat} {x' : Tree.Item} (sp' : L.Special u i x' .take) :
          ∃ v, (x'.recd.own[5]?).bind (·[0]?) = some (Ev.acc ⟨[.meet u.1 (wp u) full x'.m], .rmw .weak .rendezvousArrive none v⟩) := by
        obtain ⟨pc, arg, v, e, -⟩ := take_stages sp'
        rw [e]; simp only [Tree.allocTail, zero, ite_true]; exact ⟨_, rfl⟩
      have special {i : Nat} {x' : Tree.Item} (hx : L.At u i x') (one : x'.act.meets = 1) (e' : (L.due u i).beats = .take :: (L.due t ((h t).pre.length+1)).beats) : L.Special u i x' .take := by
        rcases hx.special L one with ⟨b', sp'⟩ | ⟨bs', e1, -⟩
        · rw [sp'.now] at e'; obtain rfl := (List.cons.inj e').1; exact sp'
        · rw [e1] at e'; cases e'
      rcases Nat.lt_or_eq_of_le (most u hc hw) with lt | eq
      · rw [now, List.length_cons] at lt
        obtain ⟨i, lt', x', hx, good, e1, e2⟩ := L.passed (by rw [L.first]; exact end_ u hc hw) le_rfl (Nat.le_of_lt_succ lt)
        obtain ⟨v, hv⟩ := stage (special hx (hx.one (by rw [e1, e2]) rfl) e1)
        obtain ⟨a, ha⟩ := (h u).here i lt' i le_rfl (p := 5) (q := 0) (z := _) (by rw [ownAt, hx.runs]; exact hv)
        exact ⟨i, x', a, hx, e1, v, ha⟩
      · have e1 : rem L u = rem L t := (Top.over (t := u) most hc hw).eq_of_length eq
        have mu : Top L u := fun w h1 h2 => by rw [e1]; exact most w (h1.trans hc) (h2.trans hw)
        rcases stop L u (fin u) with done | ⟨x', p', j', y', b', s'⟩
        · rw [now, rem, L.over u done] at e1; cases e1
        rcases s'.front fin mu with ⟨_, _, -, -, e', -⟩ | ⟨le', b'', sp'⟩
        · rw [e1, now] at e'; cases e'
        have e2 := e1.trans now
        obtain rfl : Beat.take = b'' := (List.cons.inj (e2.symm.trans sp'.now)).1
        obtain ⟨v, hv⟩ := stage sp'
        obtain ⟨a, ha⟩ := s'.before (i := (h u).pre.length) (q := 5) (n := 0) (z := _) (.inr ⟨rfl, by
          have own := s'.own; have bl := s'.blocks
          obtain ⟨pc, arg, v, e, -⟩ := take_stages sp'
          rw [e] at own
          obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' le'
          have no := s'.room takes sp' zero
          simp only [Tree.allocTail, zero, ite_true] at own
          rcases p' with _ | _ | _ | _ | _ | p' <;> rcases j' with _ | j' <;> simp [Tree.met] at own no
          all_goals first
            | omega
            | (subst own; simp [_root_.Lachesis.Op.blocks] at bl)⟩) (by rw [ownAt, show S.runs u = S.H.runs u from rfl, s'.at_.runs]; exact hv)
        exact ⟨_, x', a, s'.at_, e2, v, ha⟩
    obtain ⟨v, ha⟩ := ha
    rw [same hc hw hx e', hc, hw] at ha
    exact ⟨a.1, _, _, _, _, _, a.2, by omega, S.ev_iff.1 ha⟩

end Stall
end Lachesis.GatedDelta
