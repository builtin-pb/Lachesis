import Proofs.Small.T04.Runs
import Proofs.Kit.Finish
import Proofs.Kit.Warp.Later

namespace Lachesis.T04

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-! ## A launch's threads -/

section Line

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat} {allocs : List Alloc}
include hd

/-- **Every thread's progress** (`progress`), at its `%ctaid.x` and `%tid.x`. -/
theorem th_progress (hB : B ≤ 1024) (hdyn : 4 * B ≤ D) (th : Th G B D args allocs) (f : List Loc → Val) (ins : Nat → Offers)
    (hins : ∀ k, (ins k).all (·.site == k) = true ∧ (ins k).all (·.arg == 0) = true) (u0 w0 u w : Val) (sum : Nat → Nat → Nat)
    (hsum : ∀ a b, (AluOp.flt .add Float.f32 1 .rn false false).gives [a, b] (sum a b) = true)
    {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : A ((KLaunch.line G B D args allocs).env d th.1 th.2) th.1 th.2 B s rs)
    (hx : ¬Exited ((KLaunch.line G B D args allocs).env d th.1 th.2) s)
    (hbar : s.pc = 18 ∨ s.pc = 30 → s.fault = false)
    (h13 : s.pc = 13 → (((KLaunch.line G B D args allocs).env d th.1 th.2).bytes (.sp .global) 4 4
      (s.num ((KLaunch.line G B D args allocs).env d th.1 th.2) (.disp 14 64 0))).isSome)
    (h40 : s.pc = 40 → (((KLaunch.line G B D args allocs).env d th.1 th.2).bytes (.sp .global) 4 4
      (s.num ((KLaunch.line G B D args allocs).env d th.1 th.2) (.disp 31 64 0))).isSome) :
    ∃ r s', Valid ((KLaunch.line G B D args allocs).env d th.1 th.2) s r s' ∧ ReadsBy f r ∧
      (∀ fp v, r = nc fp v → v = f fp) ∧
      (s.pc = 18 ∨ s.pc = 30 → r = barRec ((KLaunch.line G B D args allocs).env d th.1 th.2) (mt s) s.pc (ins s.pc)
        u0 w0 u w) ∧
      (s.pc ≠ 18 → s.pc ≠ 30 → r.isBar = false) ∧
      (s.pc = 28 → s' = (s.set 25 (sum (s.num ((KLaunch.line G B D args allocs).env d th.1 th.2) (.reg 24))
        (s.num ((KLaunch.line G B D args allocs).env d th.1 th.2) (.reg 23)))).adv) := by
  obtain ⟨h0, h6, h3⟩ := sregs d th
  exact progress (KLaunch.kenv (KLaunch.line G B D args allocs) d th.1 th.2) (KDecoded.is_of decoded hd)
    (by simp only [KLaunch.env, Front.threadEnv, KLaunch.clusters, (KDecoded.is_of decoded hd).cluster, Clusters.rank_one, Nat.zero_mul])
    (fun u hu => by rw [h6]; exact bytes_slot hd _ _ _ (by rw [h3] at hu; simp only [KLaunch.line]; omega) (by rw [h3] at hu; omega))
    (by rw [h0, h3]; exact (th_lt th).2)
    (by rw [h3]; exact hB) f ins hins u0 w0 u w sum hsum (by rw [h0, h6, h3]; exact hA) hx hbar h13 h40

/-- **The input element of a thread whose index is in range names four bytes**, for the launches `Buffers` states:
inside the input's allocation, aligned, each starting as a number. -/
theorem nc_bytes (hℓ : (KLaunch.line G B D args allocs).Admits d) (hb : Buffers G B args allocs)
    (th : Th G B D args allocs) {n : Nat} (hn : args[2]? = some n) (hpast : past th.1 B th.2 n = 0) {q0 : Nat}
    (hq0 : args[0]? = some q0) :
    ∃ ls, ((KLaunch.line G B D args allocs).env d th.1 th.2).bytes (.sp .global) 4 4 (iaddr q0 (gid th.1 B th.2)) =
      some ls ∧ ls.length = 4 ∧ (∀ l ∈ ls, ∃ z < 256, (KLaunch.line G B D args allocs).init d l = .num z) ∧
      ∃ a off : Nat, ls = (List.range 4).map fun j => .heap a (off + j) := by
  obtain ⟨pin, pout, n', Ai, Ao, rfl, hAi, -, hal, -, hbi, hti, hini, -, -, -, hGB⟩ := hb
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hn hq0
  subst hn hq0
  have hD := KDecoded.is_of decoded hd
  have hAi64 := hℓ.2.2.2.2.1 Ai hAi
  have hn32 : n' < 2 ^ 32 := by
    have := hℓ.2.2.2.1 params[2] n' (by rw [hD.params]; simp [params, KLaunch.line])
    simpa [params] using this
  obtain ⟨hc, ht⟩ := th_lt th
  obtain ⟨hgid, hg31⟩ := gid_eq hc ht hGB
  have hgn := past_lt (by omega) hn32 hpast
  rw [hgid] at hgn ⊢
  rw [iaddr_eq hg31 (by omega)]
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hAi
  refine ⟨_, KLaunch.elem_bytes hD hℓ (off := pin + 4 * (th.1 * B + th.2) - Ai.base) ha (by omega) (by omega)
    (by omega) (by decide) th.1 th.2, by simp, fun l hl => ?_, a, _, rfl⟩
  simp only [List.mem_map, List.mem_range] at hl
  obtain ⟨j, hj, rfl⟩ := hl
  exact KLaunch.init_byte (d := d) rfl (init_alloc (d := d) ha (hini _ (by omega) (by omega)))

/-- **The output element of a CTA names bytes**, for the launches `Buffers` states. -/
theorem out_bytes (hℓ : (KLaunch.line G B D args allocs).Admits d) (hb : Buffers G B args allocs)
    (th : Th G B D args allocs) {q1 : Nat} (hq1 : args[1]? = some q1) :
    (((KLaunch.line G B D args allocs).env d th.1 th.2).bytes (.sp .global) 4 4 (oaddr q1 th.1)).isSome := by
  obtain ⟨pin, pout, n', Ai, Ao, rfl, -, hAo, -, hal, -, -, -, hbo, hto, -, -⟩ := hb
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hq1
  subst hq1
  have hD := KDecoded.is_of decoded hd
  have hAo64 := hℓ.2.2.2.2.1 Ao hAo
  have hG := (KLaunch.line_shape hℓ).2.1
  obtain ⟨hc, -⟩ := th_lt th
  rw [oaddr_eq (by omega) (by omega)]
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hAo
  rw [KLaunch.elem_bytes hD hℓ (off := pout + 4 * th.1 - Ao.base) ha (by omega) (by omega) (by omega) (by decide)
    th.1 th.2]
  rfl

end Line

/-! ## Nothing is stuck -/

section Defined

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat} {allocs : List Alloc}
  (hℓ : (KLaunch.line G B D args allocs).Admits d) (hdyn : 4 * B ≤ D)
include hd hℓ hdyn

/-- **Nothing is stuck**, for the launches `Buffers` states: no admitted execution of runs of its threads, each from
its start, with records issued past failed lines, their meetings reading the instances read off them (`Prog.Met`),
leaves a thread where no step is valid (`¬Prog.Undefined`). Take the stuck lane with the fewest meetings: its meetings'
instances hold only the runs' records (`Prog.Stuck.prefix_meetings`). At a barrier a failed meeting needs an offer at
another line, which `Met` excludes (`Lachesis.sites`); the `ld.global.nc` reads the input element of an index in range and thread 0 stores to its CTA's
output element, at the pointers the parameters' loads returned (`arg_of`), inside their allocations (`Buffers`). -/
theorem defined (hb : Buffers G B args allocs) : ¬((KLaunch.line G B D args allocs).prog d).Undefined := by
  rintro ⟨runs, hstuck, issued, hbi, hmet, -, E, X, hx, hadm⟩
  have hB := (KLaunch.line_shape hℓ).2.2.2
  have hrun : ∀ th, ∃ s, Run (((KLaunch.line G B D args allocs).prog d).env th)
      (((KLaunch.line G B D args allocs).prog d).env th).start (runs th) s := fun th => let ⟨s, _, h, _⟩ := hbi th; ⟨s, h⟩
  have hpre : ∀ th, runs th <+: issued th := fun th => let ⟨_, tl, _, he, _⟩ := hbi th; ⟨tl, he.symm⟩
  have hL : ∀ th, Prog.Later (((KLaunch.line G B D args allocs).prog d).env th)
      (((KLaunch.line G B D args allocs).prog d).env th).start (issued th) := fun th =>
    let ⟨_, _, h, he, ht⟩ := hbi th; Prog.issued_later h he ht
  have hget : ∀ {th j r}, (runs th)[j]? = some r → (issued th)[j]? = some r := fun {th _ _} h => by
    obtain ⟨tl, htl⟩ := hpre th
    rw [← htl, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  have hph := runs_phased hd hℓ hdyn hrun
  have hlen : args.length = 3 := by obtain ⟨_, _, _, _, _, rfl, -⟩ := hb; rfl
  -- the lowest stuck lane meets only the runs' records (`Prog.Stuck.prefix_meetings`)
  obtain ⟨th, s, hs, ⟨hxs, hns⟩, hmin⟩ := Prog.Stuck.prefix_meetings (P := (KLaunch.line G B D args allocs).prog d)
    hstuck hbi fun _ _ _ _ h => (Loc.meet.inj h).2.2
  have hAs := (th_annot hd hB hdyn th).run hs
  have hins : ∀ k, Offers.all (fun _ => some ({ site := k, arg := 0 } : Offer)) (·.site == k) = true ∧
      Offers.all (fun _ => some ({ site := k, arg := 0 } : Offer)) (·.arg == 0) = true :=
    fun k => by simp [Offers.all]
  refine (fun ⟨r, s', hv, _⟩ => hns r s' hv) (th_progress hd hB hdyn th (fun _ => .num 0)
    (fun k _ => some { site := k, arg := 0 }) hins (.num 0) (.num 0) (.num 0) (.num 0)
    (fun a b => AluOp.apply (.flt .add Float.f32 1 .rn false false) [a, b])
    (fun a b => AluOp.gives_f32_apply _ _ _ _ _) hAs hxs ?_ ?_ ?_)
  · -- a failed meeting's instance offers its line everywhere (`sites`)
    rintro (hpc | hpc) <;> obtain ⟨-, hA⟩ := hAs <;> rw [hpc] at hA <;> simp only [ann] at hA
    · obtain ⟨-, q1, R, -, -, -, ⟨hf, -⟩ | ⟨-, i, hi, hrs⟩⟩ := hA
      · exact hf
      · have hm := ownAt_of_mem (mem_positions (rs := runs th) (i := R.length)
          (x := .meet (((KLaunch.line G B D args allocs).env d th.1 th.2).meet 0)
            { site := 18, arg := 0 } i) (by rw [hrs]; simp [badRec]))
        have := Lachesis.sites hmet hph hpre hm (hmin _ _ _ _ _ _ hm)
        simp [hi] at this
    · obtain ⟨q1, W, xs, a, b, f, -, -, -, -, -, -, -, -, ⟨hf, -⟩ | ⟨-, i, hi, hrs⟩⟩ := hA
      · exact hf
      · have hm := ownAt_of_mem (mem_positions (rs := runs th)
          (i := (W ++ loopR ((KLaunch.line G B D args allocs).env d th.1 th.2) th.1 th.2 B 0 xs ++
            part th.1 th.2 B xs.length a b f).length)
          (x := .meet (((KLaunch.line G B D args allocs).env d th.1 th.2).meet (xs.length + 1))
            { site := 30, arg := 0 } i) (by rw [hrs]; simp [badRec]))
        have := Lachesis.sites hmet hph hpre hm (hmin _ _ _ _ _ _ hm)
        simp [hi] at this
  · -- the input element: its address from the input pointer, the index in range
    intro hpc
    obtain ⟨-, hA⟩ := hAs
    rw [hpc] at hA
    simp only [ann] at hA
    obtain ⟨-, -, w0, w1, w2, q0, q1, n, h0, -, h2, -, h14, hpast, hrs⟩ := hA
    obtain ⟨h3, -, h5⟩ := pre_get (rs := runs th) (w0 := w0) (w1 := w1) (w2 := w2) (by rw [hrs]; exact ⟨_, rfl⟩)
    obtain ⟨a0, a1, a2, rfl⟩ : ∃ a0 a1 a2, args = [a0, a1, a2] := by
      match args, hlen with | [a0, a1, a2], _ => exact ⟨a0, a1, a2, rfl⟩
    obtain rfl := arg_of hd hℓ hdyn hx hadm hL (a := a0) (hget h3) (by simp) (by simpa [p0] using h0)
    obtain rfl := arg_of hd hℓ hdyn hx hadm hL (a := a2) (hget h5) (by simp) (by simpa [p2] using h2)
    rw [num_disp h14, show (2:Nat) ^ 64 = 18446744073709551616 from rfl, iaddr_mod]
    obtain ⟨ls, h, -⟩ := nc_bytes hd hℓ hb th rfl hpast rfl
    simp [h]
  · -- the output element: its address from the output pointer
    intro hpc
    obtain ⟨-, hA⟩ := hAs
    rw [hpc] at hA
    simp only [ann] at hA
    obtain ⟨-, -, q1, W, xs, v, nv, hW, -, -, -, -, -, h31, hrs⟩ := hA
    obtain ⟨R, ins', u0, w0', u, w, ⟨w0, w1, w2, q0, n, I, v', -, h1, -, -, rfl⟩, rfl⟩ := hW
    obtain ⟨-, h4, -⟩ := pre_get (rs := runs th) (w0 := w0) (w1 := w1) (w2 := w2) (by rw [hrs]; simp only [List.append_assoc]; exact List.prefix_append _ _)
    obtain ⟨a0, a1, a2, rfl⟩ : ∃ a0 a1 a2, args = [a0, a1, a2] := by
      match args, hlen with | [a0, a1, a2], _ => exact ⟨a0, a1, a2, rfl⟩
    obtain rfl := arg_of hd hℓ hdyn hx hadm hL (a := a1) (hget h4) (by simp) (by simpa [p1] using h1)
    rw [num_disp h31, show (2:Nat) ^ 64 = 18446744073709551616 from rfl, oaddr_mod]
    exact out_bytes hd hℓ hb th rfl

end Defined

/-! ## The tree -/

/-- The model's `add.rn.f32` of `b` and `a` (`AluOp.lanes`), `none` where PTX leaves the result a NaN it does not
fix. -/
def fadd (b a : Nat) : Option Nat :=
  match (AluOp.flt .add Float.f32 1 .rn false false).lanes [b, a] with
  | some (_, [y]) => y
  | _ => none

/-- **The tree** of a CTA of `B` threads whose first values are `x`: slot `u`'s value after round `m`, `none` where an
addition before gives a NaN PTX leaves open. Round `m + 1` adds slot `u + σ B m` and slot `u` in the kernel's order
(`add.rn.f32 %f6, %f5, %f4`: the upper slot's value first). -/
def tree (B : Nat) (x : Nat → Nat) : Nat → Nat → Option Nat
  | 0, u => some (x u)
  | m + 1, u => (tree B x m (u + σ B m)).bind fun b => (tree B x m u).bind (fadd b)

theorem fadd_gives {a b r y : Nat} (h : fadd b a = some r)
    (hg : (AluOp.flt .add Float.f32 1 .rn false false).gives [b, a] y = true) : y = r := by
  simp only [fadd, AluOp.lanes_flt_one] at h
  exact (AluOp.gives_flt_some h).1 hg

theorem σ_anti (B : Nat) {j j' : Nat} (h : j ≤ j') : σ B j' ≤ σ B j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [σ_succ]; omega

/-! ## A complete run's rounds -/

section AsyncWait

variable {env : Env Reg Loc} {c t B : Nat}

theorem get_app (as bs : List (StepOut Loc)) (k : Nat) : (as ++ bs)[as.length + k]? = bs[k]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem loopR_app : ∀ (j : Nat) (xs ys : List It),
    loopR env c t B j (xs ++ ys) = loopR env c t B j xs ++ loopR env c t B (j + xs.length) ys
  | j, [], ys => by simp [loopR]
  | j, x :: xs, ys => by
    simp only [List.cons_append, loopR, loopR_app (j + 1) xs ys, List.append_assoc, List.length_cons]
    congr 3; omega

/-- A record storing to a slot of CTA `c`. -/
def SlotSt (c : Nat) (r : StepOut Loc) : Prop := ∃ x, r.own = [[x]] ∧ wr x = true ∧ ∃ u, x.fp = slot c u

/-- **A run's stores to its CTA's array are each right before a barrier.** -/
def StBar (c : Nat) (rs : List (StepOut Loc)) : Prop :=
  ∀ i r, rs[i]? = some r → SlotSt c r → ∃ b, rs[i + 1]? = some b ∧ b.isBar = true

theorem sb_free {as bs : List (StepOut Loc)} (ha : ∀ r ∈ as, ¬SlotSt c r) (hb : StBar c bs) : StBar c (as ++ bs) := by
  intro i r hr hs
  rcases Nat.lt_or_ge i as.length with h | h
  · rw [List.getElem?_append_left h] at hr; exact absurd hs (ha r (List.mem_of_getElem? hr))
  · rw [List.getElem?_append_right h] at hr
    obtain ⟨b, hb', hbb⟩ := hb _ r hr hs
    exact ⟨b, by rw [List.getElem?_append_right (by omega), show i + 1 - as.length = i - as.length + 1 by omega]; exact hb',
      hbb⟩

theorem not_st_bar {r : StepOut Loc} (h : r.isBar = true) : ¬SlotSt c r := by
  rintro ⟨x, hx, -⟩; simp [StepOut.isBar, hx] at h

theorem sb_pair {s b : StepOut Loc} {bs : List (StepOut Loc)} (hb : b.isBar = true) (h : StBar c bs) : StBar c (s :: b :: bs) := by
  rintro (_ | _ | i) r hr hs
  · exact ⟨b, rfl, hb⟩
  · simp at hr; subst hr; exact absurd hs (not_st_bar hb)
  · obtain ⟨b', hb', hbb⟩ := h i r (by simpa using hr) hs
    exact ⟨b', by simpa using hb', hbb⟩

@[simp] theorem sb_nil : StBar c [] := fun _ _ h => by simp at h

theorem nst_e : ¬SlotSt c e := by simp [SlotSt, e]
theorem nst_ex : ¬SlotSt c ex := by simp [SlotSt, ex, wr]
theorem nst_ld {ls : List Loc} {v : Val} : ¬SlotSt c (ld ls v) := by simp [SlotSt, ld, wr, Op.writes]
theorem nst_nc {ls : List Loc} {v : Val} : ¬SlotSt c (nc ls v) := by simp [SlotSt, nc, wr, Op.writes]
theorem st_slot {u n : Nat} : SlotSt c (st (slot c u) n) := ⟨_, rfl, by simp [wr, Op.writes], u, rfl⟩
theorem nst_st {ls : List Loc} {n : Nat} (h : ∀ l ∈ ls, l.ByteAt none) : ¬SlotSt c (st ls n) := by
  rintro ⟨x, hx, -, u, hu⟩
  simp only [st, List.cons.injEq, and_true] at hx
  subst hx
  have hb := h (.byte "s" (some (c, none)) (4 * u)) (by simp [Ev.fp] at hu; rw [hu]; simp [slot])
  simp [Loc.ByteAt] at hb

section Bar

variable (hbar : ∀ m k ins u0 w0 u w, (barRec env m k ins u0 w0 u w).isBar = true)
include hbar

theorem sb_loop (hg : ∀ al k n ls, env.bytes (.sp .global) al k n = some ls → ∀ l ∈ ls, l.ByteAt none)
    {Z : List (StepOut Loc)} (hZ : StBar c Z) : ∀ (j : Nat) (xs : List It), StBar c (loopR env c t B j xs ++ Z)
  | _, [] => by simpa [loopR] using hZ
  | j, it :: xs => by
    have ih := sb_loop hg hZ (j + 1) xs
    by_cases ht : t < σ B j
    · have := sb_free (as := [e, e, e, e, ld (slot c t) it.a, ld (slot c (t + σ B j)) it.b, e]) (by simp [nst_e, nst_ld])
        (sb_pair (s := st (slot c t) it.f) (hbar (j + 1) 30 it.ins it.u0 it.w0 it.u it.w)
          (sb_free (as := [e, e, e]) (by simp [nst_e]) ih))
      simpa [loopR, It.recs, part, ht] using this
    · have := sb_free (as := [e, e, barRec env (j + 1) 30 it.ins it.u0 it.w0 it.u it.w, e, e, e])
        (by simp [nst_e, not_st_bar (hbar _ _ _ _ _ _ _)]) ih
      simpa [loopR, It.recs, part, ht] using this

/-- **Each store of a complete run to its CTA's array is right before a barrier.** -/
theorem sb_done (hg : ∀ al k n ls, env.bytes (.sp .global) al k n = some ls → ∀ l ∈ ls, l.ByteAt none)
    {q1 : Nat} {W P : List (StepOut Loc)} {xs : List It} (hW : Start env c t B q1 W) (hP : Fin0 env c t q1 P) :
    StBar c (W ++ loopR env c t B 0 xs ++ P ++ [ex]) := by
  obtain ⟨R, ins, u0, w0', u, w, ⟨w0, w1, w2, q0, n, I, v, -, -, -, hF, rfl⟩, rfl⟩ := hW
  have hfin : StBar c (P ++ [ex]) := by
    refine sb_free ?_ (by simpa using sb_free (as := [ex]) (by simp [nst_ex]) (sb_nil (c := c)))
    rcases hP with ⟨-, rfl⟩ | ⟨-, v, nv, ls, -, hls, rfl⟩
    · simp [nst_e]
    · simp [nst_e, nst_ld, nst_st (hg _ _ _ _ hls)]
  have hpre : ∀ r ∈ pre w0 w1 w2 ++ I ++ [e, e, e], ¬SlotSt c r := by
    rcases hF with ⟨-, rfl, -⟩ | ⟨-, ls, x, -, -, rfl⟩ <;> simp [pre, nst_e, nst_ld, nst_nc]
  have := sb_free hpre (sb_pair (s := st (slot c t) v) (hbar 0 18 ins u0 w0' u w)
    (sb_free (as := [e, e, e]) (by simp [nst_e]) (sb_loop (t := t) (B := B) hbar hg hfin 0 xs)))
  simpa using this

end Bar

/-- Past a store to a slot, a later record other than a barrier is of a later round. -/
theorem rnd_past {rs : List (StepOut Loc)} (h : StBar c rs) {i i' : Nat} {r r' : StepOut Loc} (hr : rs[i]? = some r)
    (hs : SlotSt c r) (hr' : rs[i']? = some r') (hb' : r'.isBar = false) (hlt : i < i') : rnd rs i < rnd rs i' := by
  obtain ⟨b, hb, hbb⟩ := h i r hr hs
  have hne : i + 1 ≠ i' := by rintro rfl; rw [hb] at hr'; cases hr'; simp [hbb] at hb'
  have h1 := Phased.rnd_lt hb hbb (show i + 1 < i' by omega)
  have h2 := Phased.rnd_le_succ rs i
  omega

/-- **A round holds one store to a slot, after the round's other records.** -/
theorem st_last {rs : List (StepOut Loc)} (h : StBar c rs) {i i' : Nat} {r r' : StepOut Loc} (hr : rs[i]? = some r)
    (hs : SlotSt c r) (hr' : rs[i']? = some r') (hb' : r'.isBar = false) (he : rnd rs i' = rnd rs i) : i' ≤ i := by
  by_contra hlt
  exact absurd he (Nat.ne_of_gt (rnd_past h hr hs hr' hb' (by omega)))

section At

variable (hbar : ∀ m k ins u0 w0 u w, (barRec env m k ins u0 w0 u w).isBar = true)
include hbar

/-- **Iteration `j`'s loads and store** below its stride, past the first barrier's records `W` and the first `j`
iterations: of round `j + 1`. -/
theorem iter_at {W rest : List (StepOut Loc)} (hW : (W.filter StepOut.isBar).length = 1) {xs : List It} {j : Nat}
    (hj : j < xs.length) (ht : t < σ B j) :
    ∃ L, (W ++ loopR env c t B 0 xs ++ rest)[L + 4]? = some (ld (slot c t) xs[j].a) ∧
      (W ++ loopR env c t B 0 xs ++ rest)[L + 5]? = some (ld (slot c (t + σ B j)) xs[j].b) ∧
      (W ++ loopR env c t B 0 xs ++ rest)[L + 7]? = some (st (slot c t) xs[j].f) ∧
      ∀ k ≤ 7, rnd (W ++ loopR env c t B 0 xs ++ rest) (L + k) = j + 1 := by
  have hlen : (xs.take j).length = j := by simp; omega
  have hs : W ++ loopR env c t B 0 xs ++ rest = (W ++ loopR env c t B 0 (xs.take j)) ++
      ([e, e, e, e, ld (slot c t) xs[j].a, ld (slot c (t + σ B j)) xs[j].b, e, st (slot c t) xs[j].f] ++
        ([barRec env (j + 1) 30 xs[j].ins xs[j].u0 xs[j].w0 xs[j].u xs[j].w, e, e, e] ++
          loopR env c t B (j + 1) (xs.drop (j + 1)) ++ rest)) := by
    conv_lhs => rw [← List.take_append_drop j xs, List.drop_eq_getElem_cons hj, loopR_app, hlen]
    simp [loopR, It.recs, part, ht]
  have hbars : ((W ++ loopR env c t B 0 (xs.take j)).filter StepOut.isBar).length = j + 1 := by
    rw [List.filter_append, List.length_append, hW, loop_bars hbar, hlen]; omega
  refine ⟨(W ++ loopR env c t B 0 (xs.take j)).length, ?_⟩
  rw [hs]
  refine ⟨by rw [get_app]; rfl, by rw [get_app]; rfl, by rw [get_app]; rfl, fun k hk => ?_⟩
  rw [Phased.rnd_app, hbars, Phased.rnd_free (by simp [e, ld, st, StepOut.isBar]) (by simp; omega)]

/-- **Thread 0's last load**, of slot 0, and its store to the output: past every iteration, of round `1 + xs.length`. -/
theorem fin_at {W : List (StepOut Loc)} (hW : (W.filter StepOut.isBar).length = 1) {xs : List It} {v : Val} {nv : Nat}
    {ls : List Loc} :
    (W ++ loopR env c t B 0 xs ++ [e, e, ld (slot c 0) v, e, e, e, st ls nv] ++ [ex])[(W ++ loopR env c t B 0 xs).length + 2]? =
        some (ld (slot c 0) v) ∧
      (W ++ loopR env c t B 0 xs ++ [e, e, ld (slot c 0) v, e, e, e, st ls nv] ++ [ex])[(W ++ loopR env c t B 0 xs).length + 6]? =
        some (st ls nv) ∧
      rnd (W ++ loopR env c t B 0 xs ++ [e, e, ld (slot c 0) v, e, e, e, st ls nv] ++ [ex])
        ((W ++ loopR env c t B 0 xs).length + 2) = xs.length + 1 := by
  have hbars : ((W ++ loopR env c t B 0 xs).filter StepOut.isBar).length = xs.length + 1 := by
    rw [List.filter_append, List.length_append, hW, loop_bars hbar]; omega
  rw [List.append_assoc (W ++ loopR env c t B 0 xs)]
  refine ⟨by rw [get_app]; rfl, by rw [get_app]; rfl, ?_⟩
  rw [Phased.rnd_app, hbars, Phased.rnd_free (by simp [e, ld, st, StepOut.isBar]) (by simp)]

end At

/-- **The store of round 0**: the first value's, before the first barrier. -/
theorem store0_at {w0 w1 w2 : Val} {I rest : List (StepOut Loc)} {v : Nat} (hI : ∀ r ∈ I, r.isBar = false) :
    (pre w0 w1 w2 ++ I ++ [e, e, e, st (slot c t) v] ++ rest)[(pre w0 w1 w2 ++ I).length + 3]? =
        some (st (slot c t) v) ∧
      rnd (pre w0 w1 w2 ++ I ++ [e, e, e, st (slot c t) v] ++ rest) ((pre w0 w1 w2 ++ I).length + 3) = 0 := by
  have hp : ∀ r ∈ pre w0 w1 w2, r.isBar = false := by simp [pre, e, ld, StepOut.isBar]
  have h4 : ∀ r ∈ [e, e, e, st (slot c t) v], r.isBar = false := by simp [e, st, StepOut.isBar]
  refine ⟨by rw [List.append_assoc (pre w0 w1 w2 ++ I), get_app]; rfl, Phased.rnd_free (fun r hr => ?_) (by simp; omega)⟩
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_append.1 hr with hr | hr
    · exact hp r hr
    · exact hI r hr
  · exact h4 r hr

/-- The records through the first barrier hold one barrier record. -/
theorem start_bars (hbar : ∀ m k ins u0 w0 u w, (barRec env m k ins u0 w0 u w).isBar = true)
    (hg : ∀ al k n ls, env.bytes (.sp .global) al k n = some ls → ∀ l ∈ ls, l.ByteAt none) {q1 : Nat}
    {W : List (StepOut Loc)} (hW : Start env c t B q1 W) : (W.filter StepOut.isBar).length = 1 := by
  obtain ⟨R, ins, u0, w0, u, w, hR, rfl⟩ := hW
  rw [List.filter_append, round0_bars hbar hg hR]; simp [hbar, show e.isBar = false from rfl]

/-- **The iterations a complete run makes**: `log₂ B`, the halvings of `B` before 0. -/
theorem its_log {xs : List It} (hits : Its t B xs) (hσ : σ B xs.length = 0) (hB0 : 0 < B) : xs.length = Nat.log2 B := by
  have h1 : B < 2 ^ (xs.length + 1) := by
    simpa [σ, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff, Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos _)] using hσ
  rcases xs.length.eq_zero_or_pos with h0 | hpos
  · rw [h0] at h1 ⊢; exact ((Nat.log2_lt (by omega)).2 h1 |> fun h => by omega)
  · have h2 := (hits (xs.length - 1) xs[xs.length - 1] (List.getElem?_eq_getElem (by omega))).1
    have h3 : 2 ^ xs.length ≤ B := by
      by_contra h
      apply h2
      simp only [σ, Nat.shiftRight_eq_div_pow, Nat.sub_add_cancel hpos]
      exact Nat.div_eq_of_lt (by omega)
    have := (Nat.log2_lt (by omega)).2 h1
    have := (Nat.le_log2 (by omega)).2 h3
    omega

end AsyncWait

/-- Thread `u`'s first value in CTA `c` of `B` threads, for the input pointer `pin` and the count `n`: where its global
index `g = cB + u` is below `n` read as a `.s32` (`setp.ge.s32`; a count of `2^31` or more is negative), its input
element, the number the four bytes at `pin + 4g` start as, least significant first; else 0. -/
def first (ℓ : KLaunch) (d : KDecoded) (B pin n c u : Nat) : Nat :=
  if ((c * B + u : Nat) : Int) < toInt 32 n then
    match (ℓ.env d c u).bytes (.sp .global) 4 4 (pin + 4 * (c * B + u)) with
    | some ls => bytesNum (ls.map (ℓ.init d))
    | none => 0
  else 0

/-- **The index tested in range** (`setp.ge.s32`) exactly where it is below the count read as a `.s32`. -/
theorem past_iff {c B t n : Nat} (hg : gid c B t < 2 ^ 31) :
    past c B t n = 0 ↔ ((gid c B t : Nat) : Int) < toInt 32 n := by
  unfold past
  generalize gid c B t = g at *
  have h1 : toInt 32 g = g := by simp [toInt]; omega
  simp only [AluOp.apply, Cmp.on, Cmp.test, h1]
  split_ifs <;> simp_all

/-! ## Complete runs -/

section Complete

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat} {allocs : List Alloc}
  (hℓ : (KLaunch.line G B D args allocs).Admits d) (hdyn : 4 * B ≤ D) {runs : Th G B D args allocs → List (StepOut Loc)}
  (hc : ((KLaunch.line G B D args allocs).prog d).Complete runs)
include hd hℓ hdyn hc

/-- A complete run's records: line 43's. -/
theorem done_of (th : Th G B D args allocs) : ∃ q1 W xs P,
    Start ((KLaunch.line G B D args allocs).env d th.1 th.2) th.1 th.2 B q1 W ∧ Its th.2 B xs ∧ σ B xs.length = 0 ∧
      Fin0 ((KLaunch.line G B D args allocs).env d th.1 th.2) th.1 th.2 q1 P ∧
      runs th = W ++ loopR ((KLaunch.line G B D args allocs).env d th.1 th.2) th.1 th.2 B 0 xs ++ P ++ [ex] := by
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels ((KDecoded.is_of decoded hd).noCancel (by simp [body]))) th
  obtain ⟨-, hA⟩ := (th_annot hd (KLaunch.line_shape hℓ).2.2.2 hdyn th).run g
  rw [exited_pc hd hℓ hdyn th g hxs] at hA
  obtain ⟨-, q1, W, xs, P, hW, hits, hσ, hP, hrs⟩ := hA
  exact ⟨q1, W, xs, P, hW, hits, hσ, hP, hrs⟩

/-- **A thread stores to its slot in round 0, and in round `m + 1` where it is below the stride.** -/
theorem own_store (o : Th G B D args allocs) {m : Nat} (hm : m = 0 ∨ (o.2 : Nat) < σ B (m - 1)) :
    ∃ i f, (runs o)[i]? = some (st (slot o.1 o.2) f) ∧ rnd (runs o) i = m := by
  obtain ⟨q1, W, xs, P, hW, hits, hσ, -, hrs⟩ := done_of hd hℓ hdyn hc o
  have hg : ∀ al k n ls, ((KLaunch.line G B D args allocs).env d o.1 o.2).bytes (.sp .global) al k n = some ls →
      ∀ l ∈ ls, l.ByteAt none := fun _ _ _ _ h => KLaunch.bytes_plain _ _ _ _ _ _ _ h
  rcases m with _ | j
  · obtain ⟨R, ins, u0, w0', u, w, ⟨w0, w1, w2, q0, n, I, v, -, -, -, hF, rfl⟩, rfl⟩ := hW
    obtain ⟨h1, h2⟩ := store0_at (c := o.1) (t := o.2) (w0 := w0) (w1 := w1) (w2 := w2) (v := v)
      (rest := [barRec ((KLaunch.line G B D args allocs).env d o.1 o.2) 0 18 ins u0 w0' u w, e, e, e] ++
        loopR ((KLaunch.line G B D args allocs).env d o.1 o.2) o.1 o.2 B 0 xs ++ P ++ [ex])
      (fun r hr => (first_data hg hF r hr).isBar)
    rw [hrs]; simp only [List.append_assoc] at h1 h2 ⊢
    exact ⟨_, v, h1, h2⟩
  · have ht : (o.2 : Nat) < σ B j := by simpa using hm
    have hj : j < xs.length := by
      by_contra h; have := σ_anti B (show xs.length ≤ j by omega); omega
    obtain ⟨L, -, -, h7, hr⟩ := iter_at (env := (KLaunch.line G B D args allocs).env d o.1 o.2)
      (fun _ _ _ _ _ _ _ => rfl) (start_bars (fun _ _ _ _ _ _ _ => rfl) hg hW)
      (rest := P ++ [ex]) hj ht
    rw [hrs, List.append_assoc _ P]
    exact ⟨L + 7, _, h7, hr 7 le_rfl⟩

/-- Each complete run's stores to its CTA's array are right before a barrier (`sb_done`). -/
theorem sb_runs (th : Th G B D args allocs) : StBar th.1 (runs th) := by
  obtain ⟨q1, W, xs, P, hW, -, -, hP, hrs⟩ := done_of hd hℓ hdyn hc th
  rw [hrs]
  exact sb_done (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ h => KLaunch.bytes_plain _ _ _ _ _ _ _ h) hW hP

end Complete

/-! ## A slot's writers -/

section Writer

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat} {allocs : List Alloc}
  (hℓ : (KLaunch.line G B D args allocs).Admits d) (hdyn : 4 * B ≤ D) {runs : Th G B D args allocs → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run ((KLaunch.line G B D args allocs).env d th.1 th.2)
    ((KLaunch.line G B D args allocs).env d th.1 th.2).start (runs th) s)
  {E : Type} {X : Exec (ids (Th G B D args allocs) Nat Nat Loc) E}
  (hx : ((KLaunch.line G B D args allocs).prog d).Executes runs X)
include hd hℓ hdyn hrun hx

/-- **A write of a byte of slot `u` of CTA `c`** is a store of slot `u`'s thread, at a record of round `m` that
`SlotAcc` lets it write. -/
theorem slot_writer {w : E} (hw : X.Writes w) (hwi : ¬X.IsInit w) {c u jy : Nat} (hjy : jy < 4)
    (hl : X.In w (.byte "s" (some (c, none)) (4 * u + jy))) :
    ∃ (o : Th G B D args allocs) (i : Nat) (act : Op Empty .thread) (rr : StepOut Loc), (o.1 : Nat) = c ∧ (o.2 : Nat) = u ∧
      X.ev w = .own o (o, i) 0 (.acc ⟨(slot o.1 u), act⟩) ∧ act.writes = true ∧ Ev.Data o.1 (.acc ⟨(slot o.1 u), act⟩) ∧
      (runs o)[i]? = some rr ∧
      rr.own = [[.acc ⟨(slot o.1 u), act⟩]] ∧ SlotAcc o.2 B (rnd (runs o) i) u true := by
  have hph := runs_phased hd hℓ hdyn hrun
  obtain ⟨name, -, -, hn, -⟩ := id hx
  obtain ⟨th', i', k', fp, act, hw'e, hfp⟩ := write_of hd hℓ hdyn hrun hx hw hwi
  have hlw : Loc.byte "s" (some (c, none)) (4 * u + jy) ∈ fp := by simpa [Exec.In, Exec.fp, hw'e, Ev.fp] using hl
  obtain ⟨u', rfl⟩ : ∃ u', fp = slot th'.1 u' := by
    rcases hfp with h | hnb | ⟨-, w0, w1, w2, q1, -, -, hbytes⟩
    · exact h
    · exact (hnb _ hlw _ rfl).elim
    · have h := KLaunch.bytes_plain _ _ _ _ _ _ _ hbytes _ hlw
      simp [Loc.ByteAt] at h
  obtain ⟨jw, hjw, hjw'⟩ := List.mem_map.1 hlw
  simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq, and_true, true_and] at hjw'
  obtain ⟨hc', hb'⟩ := hjw'
  have hjw4 := List.mem_range.1 hjw
  obtain rfl : u = u' := by omega
  have hw'd : act.writes = true := by simpa [Exec.Writes, Exec.acc?, hw'e] using hw
  obtain ⟨i'', j'', rr, hti, -, hrr, hsh⟩ := Phased.own_shape hn hph hw'e
  obtain ⟨-, rfl, -, hd'⟩ : rr.isBar = false ∧ k' = 0 ∧ j'' = 0 ∧ Ev.Data th'.1 (.acc ⟨(slot th'.1 u), act⟩) := by
    rcases hsh with h | ⟨ins, u0, w0, u1, w1, -, h⟩ | ⟨ins, -, -, -, h⟩
    · exact h
    · rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> simp [slot] at h
    · cases h
  obtain rfl : i' = i'' := (Prod.mk.inj hti).2
  obtain ⟨rr', hrr', hro'⟩ := rec_of_ev hd hℓ hdyn hrun hx hw'e hd'
  have hsa := runs_slots hd hℓ hdyn hrun th' i' rr' _ hrr' hro' hd' "s" th'.1 (4 * u + jy)
    (by simp only [Ev.fp, slot, List.mem_map, List.mem_range]; exact ⟨jw, hjw4, by rw [hb']⟩)
  simp only [wr, hw'd, show (4 * u + jy) / 4 = u by omega] at hsa
  obtain ⟨-, -, hsa⟩ := hsa
  have hu : (th'.2 : Nat) = u := by
    unfold SlotAcc at hsa; simp only [Bool.true_eq_false, and_false, or_false, and_true] at hsa; omega
  exact ⟨th', i', act, rr', hc', hu, hw'e, hw'd, hd', hrr', hro', hsa⟩

end Writer

/-! ## The value -/

section Value

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat} {allocs : List Alloc}
  (hℓ : (KLaunch.line G B D args allocs).Admits d) (hdyn : 4 * B ≤ D) {runs : Th G B D args allocs → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run ((KLaunch.line G B D args allocs).env d th.1 th.2)
    ((KLaunch.line G B D args allocs).env d th.1 th.2).start (runs th) s)
  {E : Type} {X : Exec (ids (Th G B D args allocs) Nat Nat Loc) E}
  (hx : ((KLaunch.line G B D args allocs).prog d).Executes runs X) (hadm : X.Admitted)
include hd hℓ hdyn hrun hx hadm

/-- **A load of a slot returns its owner's store of the round before**: where thread `t`'s load of slot `u` is of round
`m + 1` and slot `u`'s thread `o` stores to it in round `m`, the load returns that store's value (`LemLast.rv_last`).
Every other store to the slot is `o`'s (`SlotAcc`): of an earlier round (before it in program order), of round `m`
(the round's one store, `st_last`), of round `m + 1` (then `t` is `o`, its loads before its store, `st_last`), or later
(`Rounds.cause`). -/
theorem slot_last (hsb : ∀ th, StBar th.1 (runs th)) {y : E} {t : Th G B D args allocs} {k m u : Nat} {a : Val}
    (hy : X.ev y = .own t (t, k) 0 (.acc ⟨(slot t.1 u), .read .weak .ret a⟩)) (hk : rnd (runs t) k = m + 1)
    {o : Th G B D args allocs} (ho : o.1 = t.1) (hou : (o.2 : Nat) = u) {i f : Nat}
    (hi : (runs o)[i]? = some (st (slot t.1 u) f)) (hm : rnd (runs o) i = m) : a = .num (f % 2 ^ 32) := by
  have hph := runs_phased hd hℓ hdyn hrun
  have hR := rounds hx hph
  have hx' := hx
  obtain ⟨name, -, -, hn, hro, hcta, -, hsp, -⟩ := hx'
  have hct : ∀ th : Th G B D args allocs, X.cta th = th.1 := fun th => by rw [hcta]; rfl
  obtain ⟨x, hxe⟩ := hx.own_event (t := o) (i := i) (k := 0) (j := 0)
    (x := .acc ⟨(slot t.1 u), .write .weak (f % 2 ^ 32)⟩) (by simp [ownAt, hi, st])
  have hoff : ∀ {e : E} {th : Th G B D args allocs} {i : Nat} {z : Ev Loc}, X.ev e = .own th (th, i) 0 z →
      z.Data th.1 → X.OffWords (fun c => .bar c 0) e := fun {e th i z} he hz t' hin => by
    simp only [Exec.In, Exec.fp, he] at hin
    rcases hz.fp hin with h | ⟨_, _, h⟩
    · exact h
    · cases h
  have hcause : ∀ {e e' : E} {th th' : Th G B D args allocs} {j j' : Nat} {z z' : Ev Loc},
      X.ev e = .own th (th, j) 0 z → X.ev e' = .own th' (th', j') 0 z' → X.IsMemOp e → X.IsMemOp e' → z.Data th.1 →
      z'.Data th'.1 → th.1 = th'.1 → rnd (runs th) j < rnd (runs th') j' → X.Cause e e' :=
    fun he he' hm hm' hz hz' hc hlt =>
      hR.cause hadm he he' hm hm' (hoff he hz) (hoff he' hz') (by rw [hct, hct, hc]) (by simpa [round, he, he'] using hlt)
  have hdy : Ev.Data t.1 (.acc ⟨(slot t.1 u), .read .weak .ret a⟩) :=
    ⟨fun l hl => by simp only [slot, List.mem_map] at hl; obtain ⟨j, -, rfl⟩ := hl; exact .inr ⟨_, _, rfl⟩,
      .inl ⟨_, _, rfl⟩⟩
  have hdx : Ev.Data o.1 (.acc ⟨(slot t.1 u), .write .weak (f % 2 ^ 32)⟩) :=
    ⟨fun l hl => by simp only [slot, List.mem_map] at hl; obtain ⟨j, -, rfl⟩ := hl; exact .inr ⟨_, _, by rw [ho]⟩,
      .inr (.inl ⟨_, _, rfl⟩)⟩
  have hmy : X.IsMemOp y := .inl (by simp [Exec.Reads, Exec.acc?, hy, Op.reads])
  have hmx : X.IsMemOp x := .inr (by simp [Exec.Writes, Exec.acc?, hxe, Op.writes])
  have hrv := LemLast.rv_last hadm (by simp [Exec.Reads, Exec.acc?, hy, Op.reads]) (not_init_own hy) (not_nc_acc hy)
    (by simp [Exec.Writes, Exec.acc?, hxe, Op.writes]) (by simp [Exec.fp, hxe, hy, Ev.fp]) (not_init_own hxe)
    (fun h => by subst h; rw [hxe] at hy; cases hy) (hcause hxe hy hmx hmy hdx hdy ho (by omega)) ?_
    (.inr ⟨f % 2 ^ 32, 8, by simp [Exec.wv, hxe, Exec.acc?], fun l hl => by
      simp only [Exec.fp, hy, Ev.fp, slot, List.mem_map] at hl
      obtain ⟨_, _, rfl⟩ := hl
      rw [hsp]; rfl,
      by simpa [Exec.fp, hy, Ev.fp, slot] using Nat.mod_lt f (by decide : 0 < 2 ^ 32)⟩)
  · simpa [Exec.rv, Exec.wv, hy, hxe, Op.rv?, Exec.acc?] using hrv
  intro w' hw' ⟨l, hl', hl⟩ hi' hne hne'
  have hly : l ∈ slot t.1 u := by simpa [Exec.In, Exec.fp, hy, Ev.fp] using hl
  simp only [slot, List.mem_map, List.mem_range] at hly
  obtain ⟨jy, hjy, rfl⟩ := hly
  -- the write: a store to slot `u` of `t`'s CTA, the slot's thread's, `o`
  obtain ⟨o', i', act, rr', h1, h2, hw'e, hw'd, hd', hrr', hro', hsa⟩ := slot_writer hd hℓ hdyn hrun hx hw' hi' hjy hl'
  obtain rfl : o = o' := Prod.ext (Fin.ext (by rw [ho]; exact h1.symm)) (Fin.ext (hou.trans h2.symm))
  have hst' : SlotSt o.1 rr' := ⟨_, hro', by simp [wr, hw'd], u, by simp [Ev.fp]⟩
  have hnb' : rr'.isBar = false := by simp [StepOut.isBar, hro']
  rcases Nat.lt_trichotomy (rnd (runs o) i') m with hlt | heq | hgt
  · -- an earlier round: before the store in program order
    left
    have : i' < i := by
      by_contra h; have := Phased.rnd_mono (runs o) (show i ≤ i' by omega); omega
    exact cause_of_po hro hw'e hxe (.inl this)
  · -- round `m`: the round's one store
    exfalso; apply hne
    have h1 := st_last (hsb o) hi (by rw [ho]; exact st_slot) hrr' hnb' (heq.trans hm.symm)
    have h2 := st_last (hsb o) hrr' hst' hi (by simp [st, StepOut.isBar]) (hm.trans heq.symm)
    obtain rfl : i' = i := by omega
    exact Finish.same hx hph hw'e hxe (.inr hw') hmx
  · right
    rcases Nat.lt_or_ge (m + 1) (rnd (runs o) i') with hgt' | hle
    · exact hcause hy hw'e hmy (.inr hw') hdy hd' ho.symm (by omega)
    · -- round `m + 1`: the load is `o`'s, before its store
      obtain ⟨rry, hrry, hroy⟩ := rec_of_ev hd hℓ hdyn hrun hx hy hdy
      have hsy := runs_slots hd hℓ hdyn hrun t k rry _ hrry hroy hdy "s" t.1 (4 * u + jy)
        (by simp only [Ev.fp, slot, List.mem_map, List.mem_range]; exact ⟨jy, hjy, rfl⟩)
      simp only [wr, Op.writes, show (4 * u + jy) / 4 = u by omega] at hsy
      obtain ⟨-, -, hsy⟩ := hsy
      obtain rfl : t = o := Prod.ext ho.symm
        (Fin.ext (SlotAcc.eq (hk ▸ hsy) (show SlotAcc o.2 B (m + 1) u true by rw [← (by omega : rnd (runs o) i' = m + 1)]; exact hsa) (.inr rfl)))
      have hle' := st_last (hsb t) hrr' hst' hrry (by simp [StepOut.isBar, hroy]) (by omega)
      have hne'' : k ≠ i' := by
        rintro rfl; rw [hrr'] at hrry; cases hrry; rw [hro'] at hroy; simp at hroy; subst hroy; simp [Op.writes] at hw'd
      exact cause_of_po hro hy hw'e (.inl (by omega))

/-- **An `ld.global.nc` read returns its bytes' launch contents**, where those are numbers: no store writes them
(`nc_written`), so each byte is read from its initial value (`rv_of_inits`). -/
theorem nc_value (hb : Buffers G B args allocs) {th : Th G B D args allocs} {i : Nat} {ls : List Loc} {v : Val}
    (hi : (runs th)[i]? = some (nc ls v))
    (hbyte : ∀ l ∈ ls, ∃ z < 256, (KLaunch.line G B D args allocs).init d l = .num z) :
    ∃ z, v = .num z ∧
      z % 256 ^ ls.length = bytesNum (ls.map ((KLaunch.line G B D args allocs).init d)) % 256 ^ ls.length := by
  obtain ⟨y, hy⟩ := hx.own_event (t := th) (i := i) (k := 0) (j := 0) (x := .acc ⟨ls, .nc v⟩) (by simp [ownAt, hi, nc])
  have hvs : ∀ w ∈ ls.map ((KLaunch.line G B D args allocs).init d), ∃ z < 256, w = .num z := by
    simp only [List.mem_map]; rintro _ ⟨l, hl, rfl⟩; exact hbyte l hl
  obtain ⟨z, hz, hmod⟩ := rv_of_inits (r := y) hadm (by simp [Exec.Reads, Exec.acc?, hy, Op.reads])
    (fp := ls) (by simp [Exec.fp, hy, Ev.fp]) (bytesNum (ls.map ((KLaunch.line G B D args allocs).init d)))
    (fun w l hrf => by
      by_contra hwi
      obtain ⟨hw, -, hwl, hyl⟩ := hadm.wf.rf_wf w l y hrf
      exact nc_written hd hℓ hdyn hrun hx hadm hb ⟨y, w, ⟨th, _, 0, ls, v, hy⟩, hw, hwi, l, hwl, hyl⟩)
    (fun j l v' w hl hw => by
      rw [hx.initial_value hw]
      exact bytesNum_byte hvs j _ (by simp [hl, KLaunch.prog]))
    (fun l hl => by obtain ⟨z', -, hz'⟩ := hbyte l hl; rw [hx.space]; exact (init_num_bits _ d hz' :))
  exact ⟨z, by simpa [Exec.rv, hy, Exec.acc?, Op.rv?] using hz, hmod⟩

/-- **Each store to a slot holds the tree's value at its round**, for the launches `Buffers` states, in an admitted
execution of complete runs: round 0's is the thread's first value (`nc_value`), round `m + 1`'s the `add.rn.f32` of
its loads, which return round `m`'s stores (`slot_last`). -/
theorem stored (hb : Buffers G B args allocs) {pin pout n : Nat} (ha : args = [pin, pout, n])
    (hc : ((KLaunch.line G B D args allocs).prog d).Complete runs) (m : Nat) :
    ∀ (o : Th G B D args allocs) {i f r : Nat}, (runs o)[i]? = some (st (slot o.1 o.2) f) → rnd (runs o) i = m →
      tree B (first (KLaunch.line G B D args allocs) d B pin n o.1) m o.2 = some r → f % 2 ^ 32 = r := by
  have hsb := sb_runs hd hℓ hdyn hc
  have hsame : ∀ (o : Th G B D args allocs) {i i' f f' : Nat}, (runs o)[i]? = some (st (slot o.1 o.2) f) →
      (runs o)[i']? = some (st (slot o.1 o.2) f') → rnd (runs o) i = rnd (runs o) i' → f % 2 ^ 32 = f' % 2 ^ 32 := by
    intro o i i' f f' hi hi' he
    obtain rfl : i = i' := le_antisymm (st_last (hsb o) hi' st_slot hi (by simp [st, StepOut.isBar]) he)
      (st_last (hsb o) hi st_slot hi' (by simp [st, StepOut.isBar]) he.symm)
    rw [hi] at hi'; simpa [st] using hi'
  have hg : ∀ (o : Th G B D args allocs) al k n ls, ((KLaunch.line G B D args allocs).env d o.1 o.2).bytes (.sp .global) al k n =
      some ls → ∀ l ∈ ls, l.ByteAt none := fun _ _ _ _ _ h => KLaunch.bytes_plain _ _ _ _ _ _ _ h
  induction m with
  | zero =>
    intro o i f r hi hm hr
    simp only [tree, Option.some.injEq] at hr
    subst hr
    obtain ⟨q1, W, xs, P, hW, -, -, -, hrs⟩ := done_of hd hℓ hdyn hc o
    obtain ⟨R, ins, u0, w0', u, w, ⟨w0, w1, w2, q0, n', I, v, h0, -, h2, hF, rfl⟩, rfl⟩ := hW
    obtain ⟨h1, h2'⟩ := store0_at (c := o.1) (t := o.2) (w0 := w0) (w1 := w1) (w2 := w2) (v := v)
      (rest := [barRec ((KLaunch.line G B D args allocs).env d o.1 o.2) 0 18 ins u0 w0' u w, e, e, e] ++
        loopR ((KLaunch.line G B D args allocs).env d o.1 o.2) o.1 o.2 B 0 xs ++ P ++ [ex])
      (fun r hr => (first_data (hg o) hF r hr).isBar)
    have hrs' : runs o = pre w0 w1 w2 ++ I ++ [e, e, e, st (slot o.1 o.2) v] ++
        ([barRec ((KLaunch.line G B D args allocs).env d o.1 o.2) 0 18 ins u0 w0' u w, e, e, e] ++
          loopR ((KLaunch.line G B D args allocs).env d o.1 o.2) o.1 o.2 B 0 xs ++ P ++ [ex]) := by rw [hrs]; simp
    rw [← hrs'] at h1 h2'
    rw [hsame o hi h1 (hm.trans h2'.symm)]
    -- the parameters: the input pointer and the count
    obtain ⟨h3, -, h5⟩ := pre_get (rs := runs o) (w0 := w0) (w1 := w1) (w2 := w2)
      (by rw [hrs']; simp only [List.append_assoc]; exact List.prefix_append _ _)
    subst ha
    have e0 := arg_of hd hℓ hdyn hx hadm (Prog.runs_later hrun) (a := pin) h3 (by simp) (by simpa [p0] using h0)
    have e2 := arg_of hd hℓ hdyn hx hadm (Prog.runs_later hrun) (a := n) h5 (by simp) (by simpa [p2] using h2)
    subst e0 e2
    have hb' := hb
    obtain ⟨pin', pout', n'', Ai, Ao, hargs, hAi, -, -, -, hbi, hti, -, -, -, -, hGB⟩ := hb'
    obtain ⟨rfl, rfl, rfl⟩ : q0 = pin' ∧ pout = pout' ∧ n' = n'' := by simpa using hargs
    have hAi64 := hℓ.2.2.2.2.1 Ai hAi
    have hn32 : n' < 2 ^ 32 := by
      have := hℓ.2.2.2.1 params[2] n' (by rw [(KDecoded.is_of decoded hd).params]; simp [params, KLaunch.line])
      simpa [params] using this
    obtain ⟨hc', ht'⟩ := th_lt o
    obtain ⟨hgid, hg31⟩ := gid_eq hc' ht' hGB
    unfold first
    rcases hF with ⟨hp, rfl, rfl⟩ | ⟨hp, ls, x', hls, hx', rfl⟩
    · rw [ite_eq_right (by rw [← hgid, ← past_iff (hgid ▸ hg31)]; exact hp)]; rfl
    rw [ite_eq_left (by rw [← hgid, ← past_iff (hgid ▸ hg31)]; exact hp)]
    obtain ⟨ls', hls', hl4, hbyte, -⟩ := nc_bytes hd hℓ hb o rfl hp rfl
    rw [hls] at hls'; cases hls'
    have hgn := past_lt (by omega) hn32 hp
    rw [hgid, iaddr_eq hg31 (by omega)] at hls
    rw [hls]
    have h13 : (runs o)[(pre w0 w1 w2).length + 3]? = some (nc ls x') := by
      rw [hrs']; simp only [List.append_assoc]; rw [get_app]; rfl
    obtain ⟨z, rfl, hz⟩ := nc_value hd hℓ hdyn hrun hx hadm hb h13 hbyte
    have hlt := bytesNum_lt (vs := ls.map ((KLaunch.line G B D [q0, pout, n'] allocs).init d)) (by
      simp only [List.mem_map]; rintro _ ⟨l, hl, rfl⟩; exact hbyte l hl)
    simp only [Loaded, hl4, List.length_map] at hx' hz hlt
    dsimp only
    omega
  | succ m ih =>
    intro o i f r hi hm hr
    simp only [tree, Option.bind_eq_some_iff] at hr
    obtain ⟨rb, hrb, ra, hra, hr⟩ := hr
    obtain ⟨q1, W, xs, P, hW, hits, hσ, -, hrs⟩ := done_of hd hℓ hdyn hc o
    -- the store's round lets it: below the stride
    have hsl := runs_slots hd hℓ hdyn hrun o i _ _ hi rfl
      ⟨fun l hl => by simp only [slot, List.mem_map] at hl; obtain ⟨j, -, rfl⟩ := hl; exact .inr ⟨_, _, rfl⟩,
        .inr (.inl ⟨_, _, rfl⟩)⟩ "s" o.1 (4 * o.2) (by simp [Ev.fp, slot])
    simp only [hm, wr, Op.writes, show 4 * (o.2 : Nat) / 4 = o.2 by omega] at hsl
    obtain ⟨-, -, hsl⟩ := hsl
    have ht : (o.2 : Nat) < σ B m := by
      unfold SlotAcc at hsl; simp only [Bool.true_eq_false, and_false, or_false, and_true, Nat.add_sub_cancel] at hsl; omega
    have hj : m < xs.length := by
      by_contra h; have := σ_anti B (show xs.length ≤ m by omega); omega
    obtain ⟨L, h4, h5, h7, hrn⟩ := iter_at (env := (KLaunch.line G B D args allocs).env d o.1 o.2)
      (fun _ _ _ _ _ _ _ => rfl) (start_bars (fun _ _ _ _ _ _ _ => rfl) (hg o) hW) (rest := P ++ [ex]) hj ht
    rw [← List.append_assoc, ← hrs] at h4 h5 h7 hrn
    rw [hsame o hi h7 (hm.trans (hrn 7 le_rfl).symm)]
    obtain ⟨na, nb, hna, hnb, hgv⟩ := (hits m xs[m] (List.getElem?_eq_getElem hj)).2 ht
    -- its loads return round `m`'s stores, of slots below twice the stride
    have hprev : ∀ u : Nat, u < 2 * σ B m → m = 0 ∨ u < σ B (m - 1) := by
      intro u hu
      rcases m with _ | m
      · exact .inl rfl
      · right; rw [σ_succ] at hu; simp only [Nat.add_sub_cancel]; omega
    have hσB := σ_le B m
    have hoB : (o.2 : Nat) + σ B m < (KLaunch.line G B D args allocs).nthreads := by
      have := (th_lt o).2; simp only [KLaunch.nthreads, PTX.vol, KLaunch.line]; omega
    obtain ⟨ia, fa, hia, hma⟩ := own_store hd hℓ hdyn hc o (hprev o.2 (by omega))
    obtain ⟨ib, fb, hib, hmb⟩ := own_store hd hℓ hdyn hc (o.1, ⟨o.2 + σ B m, hoB⟩) (hprev (o.2 + σ B m) (by omega))
    obtain ⟨ya, hya⟩ := hx.own_event (t := o) (i := L + 4) (k := 0) (j := 0)
      (x := .acc ⟨(slot o.1 o.2), .read .weak .ret xs[m].a⟩) (by simp [ownAt, h4, ld])
    obtain ⟨yb, hyb⟩ := hx.own_event (t := o) (i := L + 5) (k := 0) (j := 0)
      (x := .acc ⟨(slot o.1 (o.2 + σ B m)), .read .weak .ret xs[m].b⟩) (by simp [ownAt, h5, ld])
    have hva := slot_last hd hℓ hdyn hrun hx hadm hsb hya (hrn 4 (by omega)) rfl rfl hia hma
    have hvb := slot_last hd hℓ hdyn hrun hx hadm hsb hyb (hrn 5 (by omega)) (o := (o.1, ⟨o.2 + σ B m, hoB⟩)) rfl rfl hib hmb
    have ea := ih o hia hma hra
    have eb := ih (o.1, ⟨o.2 + σ B m, hoB⟩) hib hmb hrb
    rw [hva] at hna; rw [hvb] at hnb
    simp only [Loaded] at hna hnb
    obtain rfl : na = ra := by omega
    obtain rfl : nb = rb := by omega
    rw [fadd_gives hr hgv]
    exact Nat.mod_eq_of_lt (fadd_gives hr hgv ▸ AluOp.gives_f32_lt hgv)

end Value

/-! ## The facts -/

section Facts

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat} {allocs : List Alloc}
  (hℓ : (KLaunch.line G B D args allocs).Admits d) (hdyn : 4 * B ≤ D)
include hd hℓ hdyn

/-- **The output**, for the launches `Buffers` states (input pointer `pin`, output pointer `pout`, count `n`) and every
block size `B`, a power of two or not: in every admitted execution of complete runs, thread 0 of each CTA `c` stores to
the output's element `c` (the four bytes at `pout + 4c`) the CTA's tree after its `log₂ B` rounds, `tree B (first … c)
(log₂ B) 0`, where no `add.rn.f32` of the tree gives a NaN PTX leaves open (`tree … = some r`). Where `B` is not a
power of two, the loop halves the stride rounding down, so the tree drops slots (for `B = 6`, `x 2` and `x 5`): its
value need not be the sum of the inputs. Not stated: that this store is the element's last write, or, for a power of
two, that the tree holds each slot once. -/
theorem output (hb : Buffers G B args allocs) {pin pout n : Nat} (ha : args = [pin, pout, n])
    {runs : Th G B D args allocs → List (StepOut Loc)} (hc : ((KLaunch.line G B D args allocs).prog d).Complete runs)
    {E : Type} {X : Exec (ids (Th G B D args allocs) Nat Nat Loc) E}
    (hx : ((KLaunch.line G B D args allocs).prog d).Executes runs X) (hadm : X.Admitted)
    (th : Th G B D args allocs) (h0 : (th.2 : Nat) = 0) {r : Nat}
    (hr : tree B (first (KLaunch.line G B D args allocs) d B pin n th.1) (Nat.log2 B) 0 = some r) :
    ∃ st i ls, X.ev st = .own th (th, i) 0 (.acc ⟨ls, .write .weak r⟩) ∧
      ((KLaunch.line G B D args allocs).env d th.1 th.2).bytes (.sp .global) 4 4 (pout + 4 * th.1) = some ls := by
  have hrun : ∀ th, ∃ s, Run ((KLaunch.line G B D args allocs).env d th.1 th.2)
      ((KLaunch.line G B D args allocs).env d th.1 th.2).start (runs th) s := fun th => let ⟨s, g, _⟩ := hc th; ⟨s, g⟩
  have hB0 : 0 < B := by have := (th_lt th).2; omega
  obtain ⟨q1, W, xs, P, hW, hits, hσ, hP, hrs⟩ := done_of hd hℓ hdyn hc th
  have hW1 := start_bars (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ h => KLaunch.bytes_plain _ _ _ _ _ _ _ h) hW
  rcases hP with ⟨h0', -⟩ | ⟨-, v, nv, ls, hnv, hls, rfl⟩
  · exact absurd h0 h0'
  obtain ⟨hld, hst, hrn⟩ := fin_at (env := (KLaunch.line G B D args allocs).env d th.1 th.2) (c := th.1) (t := th.2)
    (B := B) (fun _ _ _ _ _ _ _ => rfl) hW1 (xs := xs) (v := v) (nv := nv) (ls := ls)
  rw [← hrs] at hld hst hrn
  -- its load of slot 0 returns its store of round `log₂ B`, the tree's value (`slot_last`, `stored`)
  obtain ⟨i0, f0, hi0, hm0⟩ := own_store hd hℓ hdyn hc th (m := xs.length) (by
    rcases hk : xs.length with _ | j
    · exact .inl rfl
    · right; rw [h0]; simpa using Nat.pos_of_ne_zero (hits j xs[j] (List.getElem?_eq_getElem (by omega))).1)
  obtain ⟨y, hy⟩ := hx.own_event (t := th) (i := (W ++ loopR ((KLaunch.line G B D args allocs).env d th.1 th.2) th.1 th.2 B 0 xs).length + 2) (k := 0) (j := 0)
    (x := .acc ⟨(slot th.1 0), .read .weak .ret v⟩) (by simp only [ownAt, hld, Option.bind_some]; rfl)
  rw [h0] at hi0
  have hv := slot_last hd hℓ hdyn hrun hx hadm (sb_runs hd hℓ hdyn hc) hy hrn rfl h0 hi0 hm0
  have ev := stored hd hℓ hdyn hrun hx hadm hb ha hc xs.length th (by rw [h0]; exact hi0) hm0
    (by rw [its_log hits hσ hB0, h0]; exact hr)
  rw [hv] at hnv; simp only [Loaded] at hnv
  obtain ⟨st', hste⟩ := hx.own_event (t := th) (i := (W ++ loopR ((KLaunch.line G B D args allocs).env d th.1 th.2) th.1 th.2 B 0 xs).length + 6) (k := 0) (j := 0)
    (x := .acc ⟨ls, .write .weak (nv % 2 ^ 32)⟩) (by simp only [ownAt, hst, Option.bind_some]; rfl)
  have hnr : nv % 2 ^ 32 = r := by omega
  rw [hnr] at hste
  -- its address: the output pointer's element `c`
  obtain ⟨R, ins, u0, w0', u, w, ⟨w0, w1, w2, q0, n', I, v', -, h1, -, -, rfl⟩, rfl⟩ := hW
  obtain ⟨-, h4, -⟩ := pre_get (rs := runs th) (w0 := w0) (w1 := w1) (w2 := w2)
    (by rw [hrs]; simp only [List.append_assoc]; exact List.prefix_append _ _)
  subst ha
  have e1 := arg_of hd hℓ hdyn hx hadm (Prog.runs_later hrun) (a := pout) h4 (by simp) (by simpa [p1] using h1)
  subst e1
  obtain ⟨pin', pout', n'', Ai, Ao, hargs, -, hAo, -, -, -, -, -, hbo, hto, -, -⟩ := hb
  obtain ⟨-, rfl, -⟩ : pin = pin' ∧ q1 = pout' ∧ n = n'' := by simpa using hargs
  have hAo64 := hℓ.2.2.2.2.1 Ao hAo
  have hG := (KLaunch.line_shape hℓ).2.1
  have hc' := (th_lt th).1
  refine ⟨st', _, ls, hste, ?_⟩
  rw [← oaddr_eq (by omega) (by omega)]; exact hls

/-- **t04 is safe** (`Prog.Safe`), for the launches `Buffers` states: nothing is undefined (`defined`); every thread's
run is at most 157 steps long and no admitted execution of runs stopped anywhere is faulty (`ends`, `no_fault`); and
the program does not hang (`ends`). -/
theorem safe (hb : Buffers G B args allocs) : ((KLaunch.line G B D args allocs).prog d).Safe :=
  ⟨defined hd hℓ hdyn hb,
    ⟨157, fun _ ⟨hrun, _⟩ _ _ hx hadm => ⟨fun th => let ⟨_, g⟩ := hrun th; (ends hd hℓ hdyn).1 th g,
      fun h => no_fault hd hℓ hdyn hb hrun hx hadm (.inl h),
      fun _ => no_fault hd hℓ hdyn hb hrun hx hadm⟩⟩,
    (ends hd hℓ hdyn).2⟩

end Facts

end Lachesis.T04
