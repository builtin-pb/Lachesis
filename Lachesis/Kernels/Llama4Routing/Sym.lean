import Kernels.Llama4Routing.Tree
import Kernels.Llama4Routing.Host
import Proofs.Kit.Flow.Rules
import Proofs.Kit.Lines

/-! # One rule for each kind of line -/

namespace Lachesis.Llama4Routing
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- The premise on the parameter's loads. -/
abbrev Ok (k : KLaunch) (d : KDecoded) (t : Thread k) := Warp.ParamOk (Warp.paramVal d k) (env k d t)

abbrev At (s : State) (pc m : Nat) (b : Regs) : Prop := Flow.At (fun _ => True) s pc m b

/-- From line `pc`, after `m` meetings and with the registers `b`, the thread follows `T`, in at most `n` steps. -/
abbrev Go (k : KLaunch) (d : KDecoded) (t : Thread k) (n pc m : Nat) (b : Regs) (T : Tree) : Prop := Flow.Go (env k d t) (Ok k d t) (treePlan (env k d t)) (fun _ => True) n pc m b T

theorem Setup.text (h : Setup k d) (t : Thread k) : OfText (env k d t) line PC.size 0 := ⟨h.code t, h.window t⟩

section
variable {n pc m : Nat} {b b' : Regs} {T : Tree} {g : Guard Reg} {i : Instr Reg}

/-- A region whose words are all written may be left. -/
theorem Go.leave {σ : Nat} {R D : Words} (h : Go k d t n pc m b T) (hl : ∀ f n, R f n → D f n) : Go k d t (n + 1) pc m b (.free σ R D T) := Flow.Go.leave ⟨σ, R, D, rfl, hl⟩ h

/-! ## Records -/

/-- A line that makes a record. -/
theorem Go.record (h : Setup k d) (hp : Nat.blt pc PC.size = true) (hc : line pc = (none, i))
    (can : ∀ s, At s pc m b → ∃ r z, Valid (env k d t) s r z)
    (did : ∀ s r z, At s pc m b → Valid (env k d t) s r z → Ok k d t s r →
      ∃ tg T', (treePlan (env k d t)).does s.meets T r tg z.meets T' ∧ Flow.Sim (env k d t) (Ok k d t) (treePlan (env k d t)) n z T') :
    Go k d t (n + 1) pc m b T := fun s hs => .inr (.inr ⟨can s hs, fun r z hv ho => .inl (did s r z hs hv ho)⟩)

theorem ParamOk.value {ds : List Reg} {s : State} {r : Rec} {w j v addr : Nat} {a : Src Reg} {u : Val} (ho : Ok k d t s r)
    (hc : (env k d t).code[s.pc]? = some (none, .ld .weak (.sp .param) w ds a)) (hw : 0 < w)
    (ha : s.val (env k d t) a = some addr) (hr : Warp.ReadAt r j u) (hv : Loaded w u v) : v = Warp.paramVal d k w addr j := by
  obtain ⟨x, z, ha', rfl, hz⟩ := ho _ _ _ _ _ hc hw.ne' _ _ hr
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  exact Eq.trans hv hz

/-- One field of the parameter. -/
theorem Go.arg (h : Setup k d) (off : Nat) {w x addr : Nat} {a : Src Reg} (hp : Nat.blt pc PC.size = true) (hc : line pc = (none, .ld .weak (.sp .param) w [x] a))
    (ha : opd 0 b a = some addr) (haddr : addr = 262144 + off) (hs : (0 < w ∧ 8 % (w * 1) = 0 ∧ off % (w * 1) = 0 ∧ off + w * 1 ≤ 184))
    (cont : Go k d t n (pc + 1) m ((x, par k off w) :: b) T) : Go k d t (n + 1) pc m b T := by
  subst haddr
  obtain ⟨fps, he, hlen, ht, hv⟩ := h.field_elems t hs.1 Nat.one_pos hs.2.1 hs.2.2.1 hs.2.2.2
  obtain ⟨fp, rfl⟩ := List.length_eq_one_iff.mp hlen
  refine .record h hp hc (fun s hs => progress_ld (hs.fetch (h.text t) hp hc) (hs.kn.opd (h.text t) ha) (by simp [he])) ?_
  intro s r z hs' hval ho
  have hl := hs'.fetch (h.text t) hp hc
  obtain ⟨fs, cs, hfs, hcs, hload, rfl, rfl⟩ := valid_ldv hl hval
  rw [TState.num_of_val (hs'.kn.opd (h.text t) ha), List.length_singleton, he] at hfs
  cases hfs
  rcases cs with _ | ⟨⟨u, v⟩, _ | _⟩ <;> simp at hcs
  have e0 := ParamOk.value ho hl hs.1 (hs'.kn.opd (h.text t) ha) (j := 0) ⟨_, _, rfl⟩ (hload (u, v) (.head _))
  rw [hv 0 Nat.one_pos] at e0
  simp only [Nat.zero_mul, Nat.add_zero] at e0
  refine ⟨.quiet, T, ⟨⟨rfl, .inr ⟨_, rfl, ?_⟩⟩, rfl, rfl⟩, cont _ ⟨by simp [TState.adv, TState.set, hs'.pc], hs'.mt, ?_, hs'.rest⟩⟩
  · intro x hx; obtain rfl := List.mem_singleton.1 hx; exact ht _ (.head _)
  · rw [← e0]; exact hs'.kn.add _ _

/-- Two neighboring fields. -/
theorem Go.arg2 (h : Setup k d) (off : Nat) {w x y addr : Nat} {a : Src Reg} (hp : Nat.blt pc PC.size = true) (hc : line pc = (none, .ld .weak (.sp .param) w [x, y] a))
    (ha : opd 0 b a = some addr) (haddr : addr = 262144 + off) (hs : (0 < w ∧ 8 % (w * 2) = 0 ∧ off % (w * 2) = 0 ∧ off + w * 2 ≤ 184))
    (cont : Go k d t n (pc + 1) m ((y, par k (off + w) w) :: (x, par k off w) :: b) T) : Go k d t (n + 1) pc m b T := by
  subst haddr
  obtain ⟨fps, he, hlen, ht, hv⟩ := h.field_elems t hs.1 Nat.two_pos hs.2.1 hs.2.2.1 hs.2.2.2
  rcases fps with _ | ⟨fp, _ | ⟨fp', _ | _⟩⟩ <;> simp at hlen
  refine .record h hp hc (fun s hs => progress_ld (hs.fetch (h.text t) hp hc) (hs.kn.opd (h.text t) ha) (by simp [he])) ?_
  intro s r z hs' hval ho
  have hl := hs'.fetch (h.text t) hp hc
  obtain ⟨fs, cs, hfs, hcs, hload, rfl, rfl⟩ := valid_ldv hl hval
  rw [TState.num_of_val (hs'.kn.opd (h.text t) ha)] at hfs
  rw [show [x, y].length = 2 from rfl, he] at hfs
  cases hfs
  rcases cs with _ | ⟨⟨u, v⟩, _ | ⟨⟨u', v'⟩, _ | _⟩⟩ <;> simp at hcs
  have e0 := ParamOk.value ho hl hs.1 (hs'.kn.opd (h.text t) ha) (j := 0) ⟨_, _, rfl⟩ (hload (u, v) (.head _))
  have e1 := ParamOk.value ho hl hs.1 (hs'.kn.opd (h.text t) ha) (j := 1) ⟨_, _, rfl⟩ (hload (u', v') (.tail _ (.head _)))
  rw [hv 0 (by decide)] at e0
  rw [hv 1 (by decide)] at e1
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at e0 e1
  refine ⟨.quiet, T, ⟨⟨rfl, .inr ⟨_, rfl, ?_⟩⟩, rfl, rfl⟩, cont _ ⟨by simp [TState.adv, TState.set, hs'.pc], hs'.mt, ?_, hs'.rest⟩⟩
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ht _ (.head _)
    · obtain rfl := List.mem_singleton.1 hx; exact ht _ (.tail _ (.head _))
  · rw [← e0, ← e1]; exact (hs'.kn.add _ _).add _ _

/-- A load the tree asks for. -/
theorem Go.ld (h : Setup k d) {σ : Nat} {K : List Nat → Tree} {sp : Win} {w x addr : Nat} {a : Src Reg} {fp : Fp} (hp : Nat.blt pc PC.size = true)
    (hc : line pc = (none, .ld .weak sp w [x] a)) (ha : opd 0 b a = some addr) (he : (env k d t).bytes sp w w addr = some fp)
    (cont : ∀ v, Go k d t n (pc + 1) m ((x, v) :: b) (K [v])) : Go k d t (n + 1) pc m b (.act σ (.ld w [fp]) K) := by
  refine .record h hp hc (fun s hs => progress_ld (hs.fetch (h.text t) hp hc) (hs.kn.opd (h.text t) ha) (by simp [Env.elems_one, he])) ?_
  intro s r z hs hval _
  obtain ⟨l, u, v, rfl, hf, hrd, rfl⟩ := valid_ld (hs.fetch (h.text t) hp hc) hval
  rw [TState.num_of_val (hs.kn.opd (h.text t) ha), he] at hf
  cases hf
  refine ⟨.did σ, _, ⟨_, K, [v], rfl, ?_, by simp [Act.meets, TState.adv, TState.set], rfl⟩, cont v _ ⟨by simp [TState.adv, TState.set, hs.pc], hs.mt, hs.kn.add _ _, hs.rest⟩⟩
  exact Did.ld (cs := [(u, v)]) rfl (by simpa using hrd)

theorem Go.ld4 (h : Setup k d) {σ : Nat} {K : List Nat → Tree} {sp : Win} {w x0 x1 x2 x3 addr : Nat} {a : Src Reg} {f0 f1 f2 f3 : Fp} (hp : Nat.blt pc PC.size = true)
    (hc : line pc = (none, .ld .weak sp w [x0, x1, x2, x3] a)) (ha : opd 0 b a = some addr) (he : (env k d t).elems sp w 4 addr = some [f0, f1, f2, f3])
    (cont : ∀ v0 v1 v2 v3, Go k d t n (pc + 1) m ((x3, v3) :: (x2, v2) :: (x1, v1) :: (x0, v0) :: b) (K [v0, v1, v2, v3])) :
    Go k d t (n + 1) pc m b (.act σ (.ld w [f0, f1, f2, f3]) K) := by
  refine .record h hp hc (fun s hs => progress_ld (hs.fetch (h.text t) hp hc) (hs.kn.opd (h.text t) ha) (by simp [he])) ?_
  intro s r z hs hval _
  obtain ⟨fs, cs, hfs, hcs, hload, rfl, rfl⟩ := valid_ldv (hs.fetch (h.text t) hp hc) hval
  rw [TState.num_of_val (hs.kn.opd (h.text t) ha), show [x0, x1, x2, x3].length = 4 from rfl, he] at hfs
  cases hfs
  rcases cs with _ | ⟨⟨u0, v0⟩, _ | ⟨⟨u1, v1⟩, _ | ⟨⟨u2, v2⟩, _ | ⟨⟨u3, v3⟩, _ | _⟩⟩⟩⟩ <;> simp at hcs
  refine ⟨.did σ, _, ⟨_, K, [v0, v1, v2, v3], rfl, ?_, by simp [Act.meets, TState.adv, TState.set], rfl⟩, cont v0 v1 v2 v3 _ ⟨by simp [TState.adv, TState.set, hs.pc], hs.mt, ?_, hs.rest⟩⟩
  · exact Did.ld (cs := [(u0, v0), (u1, v1), (u2, v2), (u3, v3)]) rfl hload
  · exact (((hs.kn.add _ _).add _ _).add _ _).add _ _

theorem Go.st (h : Setup k d) {σ : Nat} {K : List Nat → Tree} {sp : Win} {x' v addr : Nat} {a x : Src Reg} {fp : Fp} (hp : Nat.blt pc PC.size = true)
    (hc : line pc = (none, .st .weak sp 4 a [x])) (ha : opd 0 b a = some addr) (hx : opd 0 b x = some v) (he : (env k d t).bytes sp 4 4 addr = some fp)
    (hv : v % 2 ^ 32 = x') (cont : Go k d t n (pc + 1) m b (K [])) : Go k d t (n + 1) pc m b (.act σ (.st fp x') K) := by
  refine .record h hp hc (fun s hs => progress_st (hs.fetch (h.text t) hp hc) (hs.kn.opd (h.text t) ha) (by simp [Env.elems_one, he]) (vs := [v]) (by simp [hs.kn.opd (h.text t) hx])) ?_
  intro s r z hs hval _
  obtain ⟨l, rfl, hf, rfl⟩ := valid_st (hs.fetch (h.text t) hp hc) hval
  rw [TState.num_of_val (hs.kn.opd (h.text t) ha), he] at hf
  cases hf
  rw [TState.num_of_val (hs.kn.opd (h.text t) hx)]
  refine ⟨.did σ, _, ⟨_, K, [], rfl, ?_, by simp [Act.meets, TState.adv], rfl⟩, cont _ ⟨by simp [TState.adv, hs.pc], hs.mt, hs.kn, hs.rest⟩⟩
  subst hv; exact Did.st

/-- A store of words of a region, which are then among those written. -/
theorem Go.stFree (h : Setup k d) {σ : Nat} {R D D' : Words} {sp : Win} {addr : Nat} {a : Src Reg} {xs : List (Src Reg)} {fps : List Fp} {vs : List Nat} (hp : Nat.blt pc PC.size = true)
    (hc : line pc = (none, .st .weak sp 4 a xs)) (ha : opd 0 b a = some addr) (hx : vals 0 b xs = some vs) (he : (env k d t).elems sp 4 xs.length addr = some fps)
    (hR : ∀ z ∈ fps.zip vs, R z.1 (z.2 % 2 ^ 32)) (hD : ∀ f u, D' f u → D f u ∨ ∃ z ∈ fps.zip vs, f = z.1 ∧ u = z.2 % 2 ^ 32) (cont : Go k d t n (pc + 1) m b (.free σ R D' T)) : Go k d t (n + 1) pc m b (.free σ R D T) := by
  refine .record h hp hc (fun s hs => progress_st (hs.fetch (h.text t) hp hc) (hs.kn.opd (h.text t) ha) (by simp [he]) (hs.kn.opds (h.text t) hx)) ?_
  intro s r z hs hval _
  obtain ⟨ls, ns, hf, hns, rfl, rfl⟩ := valid_stv (hs.fetch (h.text t) hp hc) hval
  rw [TState.num_of_val (hs.kn.opd (h.text t) ha), he] at hf
  cases hf
  obtain rfl : ns = vs := Option.some.inj (hns.symm.trans (hs.kn.opds (h.text t) hx))
  refine ⟨.free σ, _, ⟨R, D, D', T, rfl, ⟨rfl, _, rfl, ?_⟩, ?_, rfl, rfl⟩, cont _ ⟨by simp [TState.adv, hs.pc], hs.mt, hs.kn, hs.rest⟩⟩
  · intro x hx
    obtain ⟨⟨l, n⟩, hm, rfl⟩ := List.mem_map.1 hx
    exact ⟨l, _, rfl, hR _ hm⟩
  · intro f u hu
    refine (hD f u hu).imp_right fun ⟨z, hz, h1, h2⟩ => ?_
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hz
    exact ⟨j, by simp [hj, h1, h2]⟩

theorem Go.atom (h : Setup k d) {σ : Nat} {K : List Nat → Tree} {sp : Win} {x v y addr : Nat} {a c : Src Reg} {fp : Fp} (hp : Nat.blt pc PC.size = true)
    (hc : line pc = (none, .atom (.strong (.relaxed, .relaxed) .gpu) sp 4 (.alu (.add 32)) x a [c])) (ha : opd 0 b a = some addr) (hx : opd 0 b c = some v)
    (he : (env k d t).bytes sp 4 4 addr = some fp) (hy : v % 2 ^ 32 = y)
    (cont : ∀ v, Go k d t n (pc + 1) m ((x, v) :: b) (K [v])) : Go k d t (n + 1) pc m b (.act σ (.atom fp y) K) := by
  subst hy
  refine .record h hp hc (fun s hs => (show Can _ _ _ from ⟨.all, .all, ?_⟩).valid (hs.fetch (h.text t) hp hc) rfl) ?_
  · simp [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hx, he, AtomOp.arity, AluOp.arity]
  intro s r z hs hval _
  obtain ⟨_, _, hr⟩ := took (hs.fetch (h.text t) hp hc) rfl hval
  simp [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hx, he, AtomOp.arity, AluOp.arity, Option.guard_eq_some', Option.bind_eq_some_iff] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨.did σ, _, ⟨_, K, [_], rfl, Did.atom (Val.loads ..), by simp [Act.meets, TState.adv, TState.set], rfl⟩, cont _ _ ⟨by simp [TState.adv, TState.set, hs.pc], hs.mt, hs.kn.add _ _, hs.rest⟩⟩

theorem Go.fence (h : Setup k d) {o s'} (hp : Nat.blt pc PC.size = true) (hc : line pc = (none, .fence (.thread o s'))) (cont : Go k d t n (pc + 1) m b T) : Go k d t (n + 1) pc m b T := by
  refine .record h hp hc (fun s hs => (show Can _ _ _ from ⟨.all, .all, _, _, rfl⟩).valid (hs.fetch (h.text t) hp hc) rfl) ?_
  intro s r z hs hval _
  obtain ⟨_, _, hr⟩ := took (hs.fetch (h.text t) hp hc) rfl hval
  cases hr
  exact ⟨.quiet, T, ⟨⟨rfl, .inr ⟨_, rfl, by simp [QuietEv]⟩⟩, rfl, rfl⟩, cont _ ⟨by simp [TState.adv, hs.pc], hs.mt, hs.kn, hs.rest⟩⟩

theorem Go.exit (h : Setup k d) (hp : Nat.blt pc PC.size = true) (hc : line pc = (none, .exit)) : Go k d t (n + 2) pc m b .done := by
  refine .record h hp hc (fun s hs => (show Can _ _ _ from ⟨.all, .all, _, _, rfl⟩).valid (hs.fetch (h.text t) hp hc) rfl) ?_
  intro s r z hs hval _
  obtain ⟨_, _, hr⟩ := took (hs.fetch (h.text t) hp hc) rfl hval
  cases hr
  exact ⟨.quiet, .done, ⟨⟨rfl, .inr ⟨_, rfl, by simp [QuietEv]⟩⟩, rfl, rfl⟩, .inl ⟨⟨rfl, by simp [Exited]⟩, Exited.stuck (by simp [Exited])⟩⟩

/-! ## Meetings -/

theorem all_false {ins : Offers} {p : Offer → Bool} (h : ins.all p = false) : ∃ q o, ins q = some o ∧ p o = false := by
  by_contra hn
  push Not at hn
  have : ins.all p = true := by
    simp only [Offers.all, List.all_eq_true]
    intro q _
    cases hq : ins q with
    | none => rfl
    | some o => have := hn q o hq; simpa using this
  rw [this] at h; cases h

theorem Go.meeting (h : Setup k d) {i : Instr Reg} {σ : Nat} {a : Act} {K : List Nat → Tree} (hp : Nat.blt pc PC.size = true) (hc : line pc = (none, i))
    (can : ∀ s, At s pc m b → Can (env k d t) s i)
    (did : ∀ s r z, At s pc m b → Took (env k d t) s i r z →
      (∃ ans, Did (env k d t) m a ans r ∧ z.meets = m + a.meets ∧ Flow.Sim (env k d t) (Ok k d t) (treePlan (env k d t)) n z (K ans)) ∨
      Failed (env k d t) m a r) : Go k d t (n + 1) pc m b (.act σ a K) := by
  intro s hs
  refine .inr (.inr ⟨(can s hs).valid (hs.fetch (h.text t) hp hc) rfl, fun r z hv _ => ?_⟩)
  rcases did s r z hs (took (hs.fetch (h.text t) hp hc) rfl hv) with ⟨ans, hd, hm, hk⟩ | hf
  · exact .inl ⟨.did σ, _, ⟨a, K, ans, rfl, hs.mt.symm ▸ hd, hs.mt.symm ▸ hm, rfl⟩, hk⟩
  · exact .inr ⟨.failed σ, σ, a, K, rfl, rfl, hs.mt.symm ▸ hf⟩

theorem Go.shfl (h : Setup k d) {σ : Nat} {K : List Nat → Tree} {md : ShflMode} {x p v bv cv j arg : Nat} {ok : Bool} {src : Fin 32} {a y z' mk : Src Reg} (hp : Nat.blt pc PC.size = true)
    (hc : line pc = (none, .shfl md x p a y z' mk)) (hk : opd 0 b mk = some 4294967295) (ha : opd 0 b a = some v) (hb : opd 0 b y = some bv) (hz : opd 0 b z' = some cv)
    (hsrc : shflSrc md (t.2.val % 32) bv cv = (j, ok)) (hj : j % 32 = src.val) (harg : v % 2 ^ 32 = arg)
    (cont : ∀ w, Go k d t n (pc + 1) (m + 1) ((p, if ok then 1 else 0) :: (x, w) :: b) (K [w])) : Go k d t (n + 1) pc m b (.act σ (.shfl pc arg src) K) := by
  subst harg
  have hsrc : ∀ s : State, shflSrc md (env k d t).lane bv cv = (j, ok) := fun _ => hsrc
  refine .meeting h hp hc (fun s hs => ⟨.all, .all, ?_⟩) ?_
  · simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hb, hs.kn.opd (h.text t) hz, hsrc s, Option.bind_eq_bind, Option.bind_some, meetStep, Instr.mask, hs.kn.opd (h.text t) hk]
    simp only [guard, show 4294967295 % 2 ^ 32 = full from rfl, full_names, ↓reduceIte, Option.pure_def, Option.bind_some]
    exact ⟨_, _, rfl⟩
  rintro s r z hs ⟨told, pick, hr⟩
  simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hb, hs.kn.opd (h.text t) hz, hsrc s, Option.bind_eq_bind, Option.bind_some, meetStep, Instr.mask, hs.kn.opd (h.text t) hk] at hr
  simp only [guard, show 4294967295 % 2 ^ 32 = full from rfl, full_names, ↓reduceIte, Bool.and_true, Option.pure_def, Option.bind_some, Option.some.injEq] at hr
  have hq : (⟨j % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = src := Fin.ext hj
  rw [hq] at hr
  cases hn : MeetOk s told.ins with
  | true =>
    cases ho : told.ins src with
    | none =>
      simp only [hn, ho, ↓reduceIte, Option.map_none, Option.isSome_none, Bool.false_eq_true, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have := Failed.lone (e := env k d t) (m := m) (site := pc) (arg := v % 2 ^ 32) ho
      exact .inr (by simpa [meetRec, syncEvs, meetEv, hs.pc, hs.mt] using this)
    | some o =>
      simp only [hn, ho, ↓reduceIte, Option.map_some, Option.isSome_some, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine .inl ⟨[o.arg], ?_, by simp [hs.mt, Act.meets], cont o.arg _ ⟨by simp [TState.adv, TState.set, hs.pc], by simp [hs.mt], ?_, trivial⟩⟩
      · have := Did.shfl (e := env k d t) (m := m) (site := pc) (arg := v % 2 ^ 32) ho
        simpa [meetRec, syncEvs, meetEv, hs.pc, hs.mt] using this
      · exact (hs.kn.add _ _).add _ _
  | false =>
    simp only [hn, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨q, o, hq, ho⟩ := all_false hn
    have := Failed.off (e := env k d t) (m := m) (a := .shfl pc (v % 2 ^ 32) src) (arg := v % 2 ^ 32) rfl hq (.inl (by simpa [hs.pc] using ho)) ⟨by rintro _ _ _ ⟨⟩; rfl, by simp⟩
    exact .inr (by simpa [meetEv, StepOut.fail, hs.pc, hs.mt] using this)

theorem Go.elect (h : Setup k d) {σ : Nat} {K : List Nat → Tree} {x p : Nat} (hp : Nat.blt pc PC.size = true) (h1 : ∃ y, opd 0 b y = some 4294967295 ∧
    line pc = (none, .elect x p y))
    (cont : Go k d t n (pc + 1) (m + 1) ((p, if k.leader t.1 (t.2 / 32) full % 32 = t.2 % 32 then 1 else 0) :: (x, k.leader t.1 (t.2 / 32) full % 32) :: b) (K [])) : Go k d t (n + 1) pc m b (.act σ (.elect pc) K) := by
  obtain ⟨y, hy, hc⟩ := h1
  have led := KLaunch.env_elected k d t.1 (t := t.2) (by have := h.nthreads; have := t.2.isLt; omega)
  have me : (Fin.ofNat 32 (k.leader t.1 (t.2 / 32) full) = (env k d t).lane) = (k.leader t.1 (t.2 / 32) full % 32 = t.2 % 32) := propext Fin.ext_iff
  refine .meeting h hp hc (fun s hs => ⟨.all, .all, ?_⟩) ?_
  · simp only [Instr.step, Option.bind_eq_bind, meetStep, Instr.mask, Option.bind_some, hs.kn.opd (h.text t) hy, show 4294967295 % 2 ^ 32 = full from rfl, show (env k d t).elected full = _ from led, guard, full_names, ↓reduceIte, Option.pure_def]
    exact ⟨_, _, rfl⟩
  rintro s r z hs ⟨told, pick, hr⟩
  simp only [Instr.step, Option.bind_eq_bind, meetStep, Instr.mask, Option.bind_some, hs.kn.opd (h.text t) hy, show 4294967295 % 2 ^ 32 = full from rfl, show (env k d t).elected full = _ from led, me] at hr
  simp only [guard, full_names, ↓reduceIte, Bool.and_true, Option.pure_def, Option.bind_some, Option.some.injEq] at hr
  cases hn : MeetOk s told.ins with
  | true =>
    simp only [hn, ↓reduceIte, Option.isSome_some, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine .inl ⟨[], ?_, by simp [hs.mt, Act.meets], cont _ ⟨by simp [TState.adv, TState.set, hs.pc], by simp [hs.mt], (hs.kn.add _ _).add _ _, trivial⟩⟩
    simpa [meetRec, syncEvs, meetEv, hs.pc, hs.mt] using Did.elect (e := env k d t) (m := m) (site := pc) (told := told)
  | false =>
    simp only [hn, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨q, o, hq, ho⟩ := all_false hn
    have := Failed.off (e := env k d t) (m := m) (a := .elect pc) (arg := 0) rfl hq (.inl (by simpa [hs.pc] using ho)) ⟨by simp, by simp⟩
    exact .inr (by simpa [meetEv, StepOut.fail, hs.pc, hs.mt] using this)

theorem Go.bar (h : Setup k d) {σ : Nat} {K : List Nat → Tree} (hp : Nat.blt pc PC.size = true)
    (hc : line pc = (none, .bar (.imm 0) (.imm 0) .sync)) (cont : Go k d t n (pc + 1) (m + 1) b (K [])) : Go k d t (n + 1) pc m b (.act σ (.bar pc) K) := by
  refine .meeting h hp hc (fun s hs => ?_) ?_
  · obtain ⟨r, z, hv⟩ : ∃ r z, Valid (env k d t) s r z := ⟨_, _, bar_valid (ins := fun _ => none) (hs.fetch (h.text t) hp hc) hs.pc hs.mt (by rfl) (by rfl) (.num 0) (.num 0) (.num 0) (.num 0)⟩
    obtain ⟨told, pick, hc⟩ := took (hs.fetch (h.text t) hp hc) rfl hv
    exact ⟨told, pick, r, z, hc⟩
  rintro s r z hs ⟨_, _, hr⟩
  have hv := valid_of (hs.fetch (h.text t) hp hc) hr
  rcases barSync_step (hs.fetch (h.text t) hp hc) hs.mt hv with ⟨ins, u0, w0, u, w, -, rfl, rfl⟩ | ⟨ins, hi, rfl, rfl⟩
  · refine .inl ⟨[], ?_, by simp [TState.adv, hs.mt, Act.meets], cont _ ⟨by simp [TState.adv, hs.pc], by simp [TState.adv, hs.mt], hs.kn, trivial⟩⟩
    rw [hs.pc]; exact Did.bar
  · right
    rw [Bool.and_eq_false_iff] at hi
    rw [hs.pc] at hi ⊢
    rcases hi with hi | hi <;> obtain ⟨q, o, hq, ho⟩ := all_false hi
    · exact Failed.off (a := .bar pc) (b := true) rfl hq (.inl (by simpa [hs.pc] using ho)) ⟨by simp, by simp⟩
    · simpa [badRec, hs.pc] using Failed.off (e := env k d t) (m := m) (a := .bar pc) (arg := 0) rfl hq (.inr ⟨rfl, by simpa using ho⟩) ⟨by simp, by simp⟩

end

end Lachesis.Llama4Routing
