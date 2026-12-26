import Kernels.FA4Causal.Follows
import Kernels.FA4Causal.Table
import Kernels.FA4Causal.Elects
import Proofs.Kit.Warp.Answer
import Proofs.Kit.Input

/-! # An execution, whole or as far as it is done, and the world read off it -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- The threads' runs `pre`, what they may issue past a failure (`runs`), and an admitted execution of it that has with each event what comes before it in its thread. -/
structure View (k : KLaunch) (d : KDecoded) (q : Call) (pre runs : Thread k → List Rec) (H : Exec (ids (Thread k) Nat Nat Loc) E) : Prop where
  set : Setup k d q
  tails : ∀ t, ∃ s tl, Run (env k d t) (env k d t).start (pre t) s ∧ runs t = pre t ++ tl ∧ (tl = [] ∨ Prog.Past (env k d t) (pre t) s tl)
  later : ∀ t, Prog.Later (env k d t) (env k d t).start (runs t)
  met : (k.prog d).Met runs
  sched : (k.prog d).Scheduled runs
  he : (k.prog d).ExecutesUpTo runs H
  ha : H.Admitted
  back : ∀ {e : E} {t : Thread k} {i k' : Nat} {y : Ev Loc}, H.ev e = .own t (t, i) k' y → ∀ {i' k'' j : Nat} {z : Ev Loc}, i' < i ∨ i' = i ∧ k'' < k' → ownAt runs t i' k'' j = some z → ∃ e', H.ev e' = .own t (t, i') k'' z
  /-- With an operation's issue there is all its unit does. -/
  units : ∀ {i0 : E} {t : Thread k} {i n j : Nat} {r : Rec} {y : Ev Loc} {b0 : Access Loc Nat .unit}, H.ev i0 = .own t (t, i) 0 y → (runs t)[i]? = some r → r.own[0]? = some [y] → (r.unit[n]?).bind (·[j]?) = some b0 →
    ∃ e b, H.ev e = .unit i0 b ∧ b.fp = b0.fp ∧ (∀ s q v, b0.op = .read s q v → b.op = .read s q v) ∧ (∀ s n, b0.op = .write s n → b.op = .write s n) ∧ ∀ s q w v, b0.op = .rmw s q w v → b.op = .rmw s q w v
  all : (∀ e t r k', H.ev e ≠ .own t r k' .fail) ∨ ∀ {t : Thread k} {i k' j : Nat} {z : Ev Loc}, ownAt runs t i k' j = some z → ∃ e', H.ev e' = .own t (t, i) k' z

/-- No line writes through the window of the parameters. -/
theorem no_param : ∀ p < 5840, Warp.writesParam (line p).2 = false := by
  have : (List.range 5840).all (fun p => !Warp.writesParam (line p).2) = true := by decide +kernel
  exact fun p hp => by simpa using List.all_eq_true.1 this p (List.mem_range.2 hp)

namespace View
variable (V : View k d q pre runs H) {t u : Thread k} {i j k' m c w : Nat} {o o' : Offer} {ins ins' : Offers} {r : Rec} {e : E}
include V

/-- A record issued is a failure or a step's, whose accesses lie where the text's do. -/
theorem step (hi : (runs t)[i]? = some r) : (∃ (q : Rec) (s0 : State) (g : Guard Reg) (ins : Instr Reg), Warp.writesParam ins = false ∧ (env k d t).code[s0.pc]? = some (g, ins) ∧ Warp.Fp (Warp.Placed (env k d t) ins) (env k d t) s0 (ins.maskAt (env k d t) s0) q ∧ r.unit = q.unit ∧
    ∀ {k' j : Nat} {e : Ev Loc}, e ≠ .fail → ((r.own[k']?).bind (·[j]?) = some e ↔ (q.own[k']?).bind (·[j]?) = some e)) ∨ r = .fail ⟨[], []⟩ := by
  refine (Warp.later_at (V.later t) hi).imp_left fun ⟨q, s, z, hv, hu, hq⟩ => ?_
  obtain ⟨g, i, hc, hF⟩ := Warp.step_fp (Warp.env_pair V.set.dec.paired t) hv
  refine ⟨q, s, g, i, ?_, hc, hF, hu, hq⟩
  have hp : s.pc < 5840 := by have := (List.getElem?_eq_some_iff.1 hc).1; rwa [V.set.length t] at this
  have := no_param s.pc hp
  rwa [Option.some.inj ((V.set.code t (Nat.ble_eq_true_of_le hp)).symm.trans hc)] at this

omit V in
theorem fixed_space {l : Loc} (h : Setup k d q) (hl : Fixed l) : d.V.spaceOf l = .param := by
  obtain ⟨v, hv, j, -, rfl⟩ := hl
  exact Warp.param_space (by rw [h.params]; exact hv) j

theorem placed_fixed {t : Thread k} {ins : Instr Reg} (hw : Warp.writesParam ins = false) {l : Loc} (h : Warp.Placed (env k d t) ins true l) : ¬Fixed l := fun hl => by
  have hs := fixed_space V.set hl
  rcases h with ⟨w, al, n, h, hp⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | h | h
  · exact (Warp.locate_np t h).2 V.set.dec.names (fun e => by rw [hp rfl e] at hw; cases hw) hs
  · obtain ⟨v, -, j, -, h⟩ := hl; cases h
  · obtain ⟨v, -, j, -, h⟩ := hl; cases h
  · obtain ⟨v, -, j, -, h'⟩ := hl; rw [h', alloc_eq V.set] at h; cases h
  · obtain ⟨v, -, j, -, h'⟩ := hl; rw [h'] at h; cases h

/-- Nothing writes a byte that stays. -/
theorem fixed {l : Loc} (hw : H.Writes e) (hi : ¬H.IsInit e) (hl : H.In e l) : ¬Fixed l := by
  obtain ⟨name, -, -, hn, -⟩ := V.he
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own th rr k' x =>
    obtain ⟨n, j, rfl, -, hj⟩ := Prog.own_name hn hev
    cases x with
    | acc b =>
      obtain ⟨r, hr, hj⟩ := Option.bind_eq_some_iff.1 hj
      rcases V.step hr with ⟨q, s0, g, ins, hpa, -, hf, -, hq⟩ | rfl
      swap; · simp [Warp.fail_at] at hj
      obtain ⟨-, pre, sync, post, he, hs, hp, hp'⟩ := hf
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 ((hq (by simp)).1 hj)
      have h1 := List.mem_of_getElem? h1
      have h2 := List.mem_of_getElem? h2
      have hw' : b.op.writes = true := by simpa [Exec.Writes, Exec.acc?, hev] using hw
      have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
      have hmeet {c w μ m : Nat} : ¬Fixed (.meet c w μ m) := fun ⟨_, _, _, _, h⟩ => by cases h
      have side {sy la : Bool} (h : Warp.Beside (Warp.Placed (env k d th) ins) (env k d th) s0 (ins.maskAt (env k d th) s0) sy la (.acc b)) : ¬Fixed l := by
        rcases h with h | ⟨-, -, h, -⟩
        · exact placed_fixed V hpa (hw' ▸ h l hl')
        · rw [h, List.mem_singleton] at hl'; subst hl'; exact hmeet
      rw [he] at h1
      rcases List.mem_append.1 h1 with h1 | h1
      · rcases List.mem_append.1 h1 with h1 | h1
        · exact side (hp st h1 _ h2)
        · rcases hs with rfl | ⟨x, ord, told, rfl⟩
          · cases h1
          · simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl <;> simp [meetEv] at h2 <;> subst h2 <;> (rw [List.mem_singleton.1 hl']; exact hmeet)
      · exact side (hp' st h1 _ h2)
    | _ => simp [Exec.Writes, Exec.acc?, hev] at hw
  | unit i b =>
    obtain ⟨th, n, u, j, r, b0, -, hrn, hb0, -, heq⟩ := Prog.unit_name hn hev
    have hl' : l ∈ b0.fp := by rw [← congrArg Access.fp heq]; simpa [Exec.In, Exec.fp, hev] using hl
    have hw' : b0.op.writes = true := by
      have h1 : b.op.writes = true := by simpa [Exec.Writes, Exec.acc?, hev] using hw
      have h2 := congrArg (fun a => Op.writes a.op) heq
      have h3 {R R' : Type} (f : R → R') (o : Op R .unit) : (o.mapR f).writes = o.writes := by cases o <;> rfl
      simp only [h3] at h2
      rw [← h2]; exact h1
    rcases V.step hrn with ⟨q, s0, g, ins, hpa, -, hf, hq, -⟩ | rfl
    · rw [hq] at hb0
      obtain ⟨us, hus, hb⟩ := Warp.bind_getElem_mem hb0
      exact placed_fixed V hpa (hw' ▸ hf.1 us (List.mem_of_getElem? hus) b0 (List.mem_of_getElem? hb) l hl')
    · simp [StepOut.fail] at hb0

/-- **What is read of the host's bytes is what the host gave.** -/
theorem heard {k' : Nat} {fp : Fp} {s : Strength Rd} {v : Val} (he : H.ev e = .own t (t, i) k' (.acc ⟨fp, .read s .ret v⟩)) (hf : ∀ l ∈ fp, Fixed l) {a : Nat}
    (hi : ∀ (j : Nat) l, fp[j]? = some l → k.init d l = .num (a / 256 ^ j % 256)) : ∃ y, v = .num y ∧ y % 256 ^ fp.length = a % 256 ^ fp.length :=
  load_of_inits V.he V.ha he hi fun w l hrf => by
    obtain ⟨hw, -, h1, h2⟩ := V.ha.wf.rf_wf _ _ _ hrf
    by_contra hn
    exact V.fixed hw hn h1 (hf l (by simpa [Exec.In, Exec.fp, he, Ev.fp] using h2))
end View

/-! ## The world of a block -/

/-- A vote at the warp's meeting `m` found a lane. -/
def Voted (runs : Thread k → List Rec) (c w m : Nat) : Prop := ∃ (u : Thread k) (i k' j : Nat) (o : Offer) (ins : Offers), ownAt runs u i k' j = some (.meet (.meet c w full m) o ins) ∧ voteOf .ballot ins ≠ 0

/-- The answers to a thread's requests to the scheduler, in order. -/
def askOf (r : Rec) : Option Nat := match r.own with | [[.issue (.tryCancel x)]] => some x | _ => none
def asks (rs : List Rec) : List Nat := rs.filterMap askOf
/-- Those of the lane that asks for block `c`. -/
noncomputable def answers (runs : Thread k → List Rec) (c : Nat) : List Nat := if h : c < k.nctas ∧ 448 + k.leader c 14 full % 32 < k.nthreads then asks (runs (⟨c, h.1⟩, ⟨_, h.2⟩)) else []
def Yes (k : KLaunch) (r : Nat) : Bool := match clcAnswer k.clusters r with | some (some _) => true | _ => false

open Classical in
/-- **What block `c` learns** in these runs. A request that was not made counts as refused. -/
noncomputable def world (runs : Thread k → List Rec) (c : Nat) : World where
  lead w := k.leader c w full % 32
  T := ((answers runs c).takeWhile (Yes k)).length + 1
  resp n := (answers runs c).getD n 0
  hot w m := decide (Voted runs c w m)

theorem yes_lt (h : Setup k d q) {r c' : Nat} (e : clcAnswer k.clusters r = some (some c')) : c' < q.nblocks := by
  unfold clcAnswer at e
  simp only at e
  split at e; · cases e
  split at e; · cases e
  split at e
  · rename_i hg
    cases e
    simp only [KLaunch.clusters, h.host.grid] at hg ⊢
    obtain ⟨h1, h2, h3, -⟩ := hg
    unfold linearIndex Call.nblocks
    generalize bits r (clcField .x).1 (clcField .x).2 = x at *
    generalize bits r (clcField .y).1 (clcField .y).2 = y at *
    generalize bits r (clcField .z).1 (clcField .z).2 = z at *
    have e1 : y + q.heads * z + 1 ≤ q.heads * q.batches := by nlinarith
    calc _ < q.blocks * (y + q.heads * z + 1) := by nlinarith
      _ ≤ q.blocks * (q.heads * q.batches) := Nat.mul_le_mul_left _ e1
      _ = _ := by ring
  · cases e

/-- A record that asks. -/
theorem asked {r : Rec} {x : Nat} (h : askOf r = some x) : r.own = [[.issue (.tryCancel x)]] := by
  unfold askOf at h
  split at h
  · rename_i y e; cases h; exact e
  · cases h

theorem mem_tw {α : Type} {p : α → Bool} {x : α} : ∀ {l : List α}, x ∈ l.takeWhile p → p x = true
  | [], h => by cases h
  | y :: l, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · assumption
      · exact mem_tw h
    · cases h
theorem tw_stop {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α}, l[(l.takeWhile p).length]? = some x → p x = false
  | [], x, h => by cases h
  | y :: l, x, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · exact tw_stop (l := l) (by simpa using h)
    · cases h; simpa using ‹¬p y = true›

theorem yes_iff {r : Nat} : Yes k r = true ↔ ∃ c', clcAnswer k.clusters r = some (some c') := by
  unfold Yes
  rcases clcAnswer k.clusters r with _ | _ | c' <;> simp

theorem world_lawful (h : Setup k d q) (hs : (k.prog d).Scheduled runs) (t : Thread k) (hne : runs t ≠ []) : (world runs t.1).Lawful k q t.1 := by
  obtain ⟨h1, -, h3⟩ := hs
  have mem {x : Nat} (hx : x ∈ answers runs t.1) : ∃ (u : Thread k) (i : Nat), u.1 = t.1 ∧ ownAt runs u i 0 0 = some (.issue (.tryCancel x)) := by
    unfold answers at hx
    split at hx
    · rename_i hc
      obtain ⟨r, hr, e⟩ := List.mem_filterMap.1 hx
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
      have e := asked e
      exact ⟨(⟨t.1, hc.1⟩, ⟨_, hc.2⟩), i, rfl, by simp only [ownAt, hi, Option.bind_some, e]; rfl⟩
    · cases hx
  have hT : (world runs t.1).T = ((answers runs t.1).takeWhile (Yes k)).length + 1 := rfl
  have hR (n : Nat) : (world runs t.1).resp n = (answers runs t.1).getD n 0 := rfl
  have yes (n : Nat) (hn : n < ((answers runs t.1).takeWhile (Yes k)).length) : ∃ c', clcAnswer k.clusters ((world runs t.1).resp n) = some (some c') := by
    have hl := hn.trans_le (List.takeWhile_sublist (l := answers runs t.1) (Yes k)).length_le
    rw [hR, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, ← yes_iff]
    have := List.takeWhile_prefix (l := answers runs t.1) (Yes k)
    rw [← this.getElem hn]
    exact mem_tw (List.getElem_mem hn)
  refine ⟨Nat.succ_pos _, fun n hn => ?_, ?_, ?_, fun _ => rfl⟩
  · obtain ⟨c', e⟩ := yes n (by rw [hT] at hn; omega)
    exact ⟨c', yes_lt h e, e⟩
  · rw [hT, Nat.add_sub_cancel, hR]
    rcases Nat.lt_or_ge ((answers runs t.1).takeWhile (Yes k)).length (answers runs t.1).length with hl | hl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
      have hn : Yes k (answers runs t.1)[((answers runs t.1).takeWhile (Yes k)).length] = false :=
        tw_stop (List.getElem?_eq_getElem hl)
      obtain ⟨u, i, -, hu⟩ := mem (List.getElem_mem hl)
      have := h1 _ _ _ _ hu
      have hy := (not_congr (yes_iff (k := k))).1 (by rw [hn]; decide)
      change (clcAnswer k.clusters _).isSome = true at this
      rcases e : clcAnswer k.clusters ((answers runs t.1)[((answers runs t.1).takeWhile (Yes k)).length]) with _ | _ | c'
      · rw [e] at this; cases this
      · rfl
      · exact (hy ⟨c', e⟩).elim
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
      simp [clcAnswer, clcSuccess]
  · -- the blocks named are different ones, and none is this one, which runs
    let name := fun r => ((clcAnswer k.clusters r).bind id).getD 0
    have hnd : (((answers runs t.1).takeWhile (Yes k)).map name).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      refine List.Pairwise.imp_of_mem (R := fun x y => ∀ c', clcAnswer k.clusters x = some (some c') → clcAnswer k.clusters y ≠ some (some c')) (fun {x y} hx hy hR => ?_) (List.Pairwise.sublist (List.takeWhile_sublist (Yes k)) ?_)
      · obtain ⟨a, ea⟩ := yes_iff.1 (mem_tw hx)
        obtain ⟨b, eb⟩ := yes_iff.1 (mem_tw hy)
        simp only [name, ea, eb]
        intro e; exact hR a ea (by rw [eb]; exact congrArg _ (congrArg _ (show b = a from e.symm)))
      · unfold answers
        split
        · rename_i hc
          rw [asks, List.pairwise_filterMap, List.pairwise_iff_getElem]
          intro i j hi hj hij x hx y hy c' ex ey
          have := (h3 (⟨t.1, hc.1⟩, ⟨_, hc.2⟩) i c' ⟨x, 0, by simp [ownAt, List.getElem?_eq_getElem hi, asked hx], ex⟩).1 (⟨t.1, hc.1⟩, ⟨_, hc.2⟩) j ⟨y, 0, by simp [ownAt, List.getElem?_eq_getElem hj, asked hy], ey⟩
          omega
        · exact .nil
    have hself : t.1.val ∉ ((answers runs t.1).takeWhile (Yes k)).map name := by
      intro hm
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      obtain ⟨u, i, -, hu⟩ := mem ((List.takeWhile_sublist (Yes k)).subset hx)
      obtain ⟨c', e'⟩ := yes_iff.1 (mem_tw hx)
      have : c' = t.1.val := by simp only [name, e'] at e; exact e
      subst this
      exact hne ((h3 u i _ ⟨x, 0, hu, e'⟩).2 t (h.clu _))
    have hlt : ∀ x ∈ ((answers runs t.1).takeWhile (Yes k)).map name, x < q.nblocks := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨c', e'⟩ := yes_iff.1 (mem_tw hx)
      simp only [name, e']; exact yes_lt h e'
    have : (t.1.val :: ((answers runs t.1).takeWhile (Yes k)).map name) ⊆ List.range q.nblocks := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact List.mem_range.2 (h.cta t)
      · exact List.mem_range.2 (hlt y hy)
    have := ((List.nodup_cons.2 ⟨hself, hnd⟩).subperm this).length_le
    rw [hT]; simpa using this

/-- The plan of a thread. -/
noncomputable abbrev plan (q : Call) (runs : Thread k → List Rec) (t : Thread k) : List Item := items 0 (prog k q t.1 (world runs t.1) (wp t) (ln t))

/-- How far thread `t` is on its plan. -/
structure Lane (k : KLaunch) (d : KDecoded) (q : Call) (pre runs : Thread k → List Rec) (t : Thread k) (p post : List Rec) (ts : List (Option Item)) (F' : List Item) (z : State) : Prop where
  eq : pre t = p ++ post
  path : Path k d q t (plan q runs t) p ts F'
  ends : Ends k d q t z post F'
  run : Run (env k d t) (env k d t).start (pre t) z
  tail : ∃ tl, runs t = pre t ++ tl ∧ (tl = [] ∨ Prog.Past (env k d t) (pre t) z tl)

/-- Past a run that is as it should be, the thread's line had no step. -/
theorem Lane.clean {t : Thread k} {p post tl : List Rec} {ts : List (Option Item)} {F' : List Item} {z : State} (L : Lane k d q pre runs t p post ts F' z) (h : pre t = p) (ht : tl = [] ∨ Prog.Past (env k d t) (pre t) z tl) :
    tl = [] ∨ Prog.NoStep (env k d t) z ∧ Prog.Later (env k d t) z tl :=
  ht.imp_right fun g => g.resolve_right fun ⟨r, hm, hf⟩ => by cases (L.path.passes r (h ▸ hm)).symm.trans hf

/-- A thread's first line has a step. -/
theorem progress_at (h : Setup k d q) (t : Thread k) : ∃ r z, Valid (env k d t) (env k d t).start r z := by
  let W : World := ⟨fun w => k.leader t.1 w full % 32, 1, fun _ => 0, fun _ _ => false⟩
  have hW : W.Lawful k q t.1 := ⟨Nat.one_pos, fun t ht => (by change t + 1 < 1 at ht; omega), by simp [W, clcAnswer, clcSuccess], by have := h.cta t; change 1 ≤ _; omega, fun _ => rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, enough q + 400 = n + 1 := ⟨enough q + 399, by omega⟩
  have hs := follows (t := t) h hW
  rw [hn] at hs
  rcases hs with ⟨⟨h0, -⟩, -⟩ | ⟨_, h0, -⟩ | ⟨hv, -⟩
  · simp [prog, before, start] at h0
  · exact h0.elim
  · exact hv


end Lachesis.FA4Causal
