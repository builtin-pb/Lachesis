import Kernels.SparseAttention.ShieldRound
import Kernels.SparseAttention.CancelRead

/-! # The scheduler instructions and their records -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}
  {n p : Nat}

private theorem takes (h : Setup k d) (hn : Next (env k d t) s r z)
    {i : Instr Reg} (hp : s.pc = p) (hl : line p = (none,i))
    {R : Told → Pick → Rec} {f : Told → Pick → State}
    (key : ∀ u v, Instr.step (env k d t) s u v i = some (R u v,f u v)) :
    ∃ u v, r = R u v := by
  have hc : (env k d t).code[s.pc]? = some (none,i) := by
    rw [h.code t (Nat.ble_eq_true_of_le (next_goes h hn).1), hp, hl]
  rcases hn with hv | hf
  · obtain ⟨u,v,hr⟩ := took hc rfl hv
    exact ⟨u,v,(Prod.mk.inj (Option.some.inj (hr.symm.trans (key u v)))).1⟩
  · have can : Can (env k d t) s i := ⟨.all,.all,_,_,key _ _⟩
    obtain ⟨_,_,hv⟩ := can.valid hc rfl
    exact (hf.noStep.2 _ _ hv).elim

theorem Round.read (h : Setup k d) (hs : Round t n s) (hp : s.pc = p)
    {a : Src Reg} {x : Nat} (ha : rowS p 0 false 0 0 a = some x) :
    s.val (env k d t) a = some x := by
  subst p
  exact hs.known.src h (key := 0) (lane := false) ha

theorem Round.wait (h : Setup k d) (hs : Round t n s) (hn : Next (env k d t) s r z)
    (hp : s.pc = p) {w phase x v : Nat} {a b hint : Src Nat}
    (hc : line p = (none,.waitLoop .acquire .cta x a .parity b [] x false (some hint)))
    (ha : rowS p 0 false 0 0 a = some (adr w)) (hu : rowS p 0 false 0 0 hint = some 10000000)
    (hb : opd 0 (parity p (n%2)) b = some v)
    (hw : w+8 ≤ smBytes ∧ w%8=0) (hv : Phase.odd .parity v = (phase%2 == 0)) :
    ∃ u v, r = waitRec t.1 w phase u v := by
  have vb := hs.par.opd (h.ofText t) (a := b) (v := v) (by rw [hp]; exact hb)
  have step (u : Told) (v : Pick) : Instr.step (env k d t) s u v
      (.waitLoop .acquire .cta x a .parity b [] x false (some hint)) =
      some (waitRec t.1 w phase (u.own 0) (u.own 1),(s.set x 1).adv) := by
    have hex : (Exits (env k d t) x false (s.set x 1) &&
        (some (s.set x 0)).any (!Exits (env k d t) x false ·)) = true := by
      simp [Exits, Guard.eval, TState.val, TState.set]
    simp only [Instr.step, hs.read h hp ha, vb, hs.read h hp hu, h.word t (.inl rfl) hw, hv,
      Option.bind_eq_bind, Option.bind_some, Option.mapM_some, Option.map_eq_map, Option.map_some,
      iter, runBody, hex]
    rfl
  obtain ⟨u,_,hr⟩ := takes h hn hp hc (R := fun u _ => waitRec t.1 w phase (u.own 0) (u.own 1))
    (f := fun _ _ => (s.set x 1).adv) step
  exact ⟨_,_,hr⟩

theorem Round.arrive (h : Setup k d) (hs : Round t n s) (hn : Next (env k d t) s r z)
    (hp : s.pc = p) {w x tx : Nat} {a b : Src Nat}
    (hc : line p = (none,.arrive (.strong (.relaxed,.release) .cta) (.sp .shared) x a (.imm 1) b))
    (ha : rowS p 0 false 0 0 a = some (adr w)) (hb : rowS p 0 false 0 0 b = some tx)
    (hw : w+8 ≤ smBytes ∧ w%8=0) (ht : tx < 2^32) :
    ∃ v, r = arriveRec t.1 w tx v := by
  have step (u : Told) (v : Pick) : Instr.step (env k d t) s u v
      (.arrive (.strong (.relaxed,.release) .cta) (.sp .shared) x a (.imm 1) b) =
      some (arriveRec t.1 w tx (u.own 0), (s.set x (Phase.state (u.own 0) (v.num 0))).adv) := by
    simp only [Instr.step,hs.read h hp ha,hs.read h hp hb,h.word t (.inl rfl) hw,
      show s.val (env k d t) (.imm 1) = some 1 from rfl,Nat.mod_eq_of_lt ht,
      show mbCount (1%2^32) = some ⟨1,by decide⟩ from rfl,Option.bind_eq_bind,Option.bind_some]
    rfl
  obtain ⟨_,_,hr⟩ := takes h hn hp hc (R := fun u _ => arriveRec t.1 w tx (u.own 0))
    (f := fun u v => (s.set x (Phase.state (u.own 0) (v.num 0))).adv) step
  exact ⟨_,hr⟩

theorem Round.ask (h : Setup k d) (hs : Round t n s) (hn : Next (env k d t) s r z)
    (hp : s.pc = p) {a b : Src Nat} (hc : line p = (none,.tryCancel a b false))
    (ha : rowS p 0 false 0 0 a = some (adr 230688)) (hb : rowS p 0 false 0 0 b = some (adr 229624)) :
    ∃ raw u, r = askRec t.1 raw u := by
  have step (u : Told) (v : Pick) : Instr.step (env k d t) s u v (.tryCancel a b false) =
      some (askRec t.1 (v.num 0) (u.unit 0 0),s.adv) := by
    have h₈ := h.word t (o := 229624) (.inl rfl) (by decide)
    simp [Instr.step, hs.read h hp ha, hs.read h hp hb, Env.dests, h.replyBytes t, h₈, askRec]
  obtain ⟨_,_,hr⟩ := takes h hn hp hc (R := fun u v => askRec t.1 (v.num 0) (u.unit 0 0))
    (f := fun _ _ => s.adv) step
  exact ⟨_,_,hr⟩

theorem Round.told (h : Setup k d) (hs : Round t n s) (hn : Next (env k d t) s r z)
    (hp : s.pc = p) {a : Src Nat} {x : Nat}
    (hc : line p = (none,.ld .weak (.sp .shared) 16 [x] a))
    (ha : rowS p 0 false 0 0 a = some (adr 230688)) :
    ∃ v, r = toldRec t.1 v := by
  have step (u : Told) (v : Pick) : Instr.step (env k d t) s u v (.ld .weak (.sp .shared) 16 [x] a) =
      some (toldRec t.1 (u.own 0),(s.set x ((u.own 0).loaded 16 (v.num 0))).adv) := by
    simp only [Instr.step, loadStep, hs.read h hp ha, List.length_singleton,
      Env.elems_one,h.replyBytes t, Option.bind_eq_bind, Option.bind_some]
    rfl
  obtain ⟨_,_,hr⟩ := takes h hn hp hc (R := fun u _ => toldRec t.1 (u.own 0))
    (f := fun u v => (s.set x ((u.own 0).loaded 16 (v.num 0))).adv) step
  exact ⟨_,hr⟩

theorem proxy (h : Setup k d) (hn : Next (env k d t) s r z) (hp : s.pc = 2982) : r = fenceRec := by
  obtain ⟨_,_,hr⟩ := takes h hn hp (i := .fence (.proxy (.sp .shared))) rfl
    (R := fun _ _ => fenceRec) (f := fun _ _ => s.adv) (fun _ _ => rfl)
  exact hr

end Lachesis.SparseAttention.Shield
