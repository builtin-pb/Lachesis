import Proofs.Exist.PollAction
import Proofs.Kit.Step
import Proofs.Exist.Meetings

/-!
# Returning and stalled polls

Only the last value is loaded into registers. A parity wait runs the
same exit computations regardless of which object answered it. The
other premises of each step come from an arbitrary valid choice.
-/

namespace Lachesis.Exist

namespace Poll

variable {Th Cta Clu L R : Type} [DecidableEq L] [DecidableEq R]
  {P : Prog Th Cta Clu L R} {M N : Mem L} {t : Th}
  {env : Env R L} {s z : TState R} {r : StepOut L} {g : Guard R} {i : Instr R}

omit [DecidableEq L] in
private theorem clocks {val : TState R → Src R → Option Nat} {body} (h : runBody val s body = some z) :
    z.meets = s.meets ∧ z.clu = s.clu := by
  induction body generalizing s with
  | nil => cases h; exact ⟨rfl,rfl⟩
  | cons x body ih =>
    obtain ⟨o,d,xs⟩ := x
    simp only [runBody,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    have hc := ih h
    exact hc

omit [DecidableEq L] in
private theorem polled {fp} {x y : Op Empty .thread}
    (line : env.code[s.pc]? = some (g,i)) (guard : g.eval env s = some true)
    (hf : s.fault = false) (bytes : ∀ l ∈ fp, Byte P l)
    (q : Lachesis.Choice i)
    (h : Instr.step env s i q = some (⟨[[.acc ⟨fp,x⟩],[.acc ⟨fp,y⟩]],[]⟩,z))
    (hm : z.meets = s.meets) (hc : z.clu = s.clu) :
    Polled P env s ⟨[[.acc ⟨fp,x⟩],[.acc ⟨fp,y⟩]],[]⟩ z := by
  refine ⟨?_,hm,hc,rfl,?_⟩
  · unfold Valid
    rw [line]
    exact ⟨q,by simp [step,hf,guard,h]⟩
  · intro e he
    simp only [List.flatten_cons,List.flatten_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> exact ⟨_,rfl,bytes⟩

variable [Fintype Th] [DecidableEq Cta] [DecidableEq Clu]

private theorem wait {o sc d' a ph u body p pos hint} {q}
    (geo : Fit P)
    (line : (P.env t).code[s.pc]? = some (g,.waitLoop o sc d' a ph u body p pos hint))
    (guard : g.eval (P.env t) s = some true) (hf : s.fault = false)
    (ok : PollBytes P.space (P.env t) (.sp .shared) 8)
    (h : Instr.step (P.env t) s (.waitLoop o sc d' a ph u body p pos hint) q = some (r,z)) :
    Action P (P.env t) s M N := by
  obtain ⟨v,w⟩ := q
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨a',ha,fp,hb,_,hh,z',hz,_,he,x,hx,rfl,rfl⟩ := h
  obtain ⟨len,data⟩ := geo.bytes hb
  have bytes (l) (hl : l ∈ fp) : Byte P l :=
    ⟨(data l hl).1,ok _ _ hb l hl,(data l hl).2⟩
  have ne : fp ≠ [] := by intro h; simp [h] at len
  have hm := clocks hz
  suffices make : ∀ v w, ∃ z, Polled P (P.env t) s ⟨[[.acc ⟨fp,.read (.strong .relaxed sc) (.test (.parity (ph.odd x))) v⟩],
      [.acc ⟨fp,.read (.strong o sc) (.wait (.parity (ph.odd x))) w⟩]],[]⟩ z from
    reads ne bytes (.inr ⟨_,t,a',rfl,hb⟩) (fun _ => rfl) (fun v _ _ => make v v) fun v => ⟨v,make v v⟩
  intro v w
  refine ⟨z'.adv,polled line guard hf bytes (v,w) ?_ hm.1 hm.2⟩
  have hy := (Option.guard_eq_some' ()).mpr he
  simp only [Instr.step,ha,hb,hh,hz,hx,hy,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

private theorem spin {sem w k d' a body p pos} {q}
    (geo : Fit P)
    (line : (P.env t).code[s.pc]? = some (g,.spin sem w k d' a body p pos))
    (guard : g.eval (P.env t) s = some true) (hf : s.fault = false)
    (ok : PollLine P.space (P.env t) (.spin sem w k d' a body p pos))
    (h : Instr.step (P.env t) s (.spin sem w k d' a body p pos) q = some (r,z)) :
    Action P (P.env t) s M N := by
  obtain ⟨_,w₀,x₀,r₀⟩ := q
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨y,ha,fp,hb,c,hc,_,hg,s₀,hs,rfl,rfl⟩ := h
  obtain ⟨hx₀,small,back⟩ := (Option.guard_eq_some' _).mp hg
  obtain ⟨len,data⟩ := geo.bytes hb
  obtain ⟨hw,hk⟩ := ok
  have bytes (l) (hl : l ∈ fp) : Byte P l :=
    ⟨(data l hl).1,hw _ _ hb l hl,(data l hl).2⟩
  have ne : fp ≠ [] := by intro h; simp [h] at len; omega
  have make (v u : Val) (x : Nat) (z' : TState R) (hx : Loaded k u x) (hz : iter (P.env t) s d' body x = some z') :=
    polled (P := P) (z := z'.adv) (x := .read sem (.test c) v) (y := .read sem (.wait c) u) line guard hf bytes (v,u,x,r₀)
      (by
        have ok := (Option.guard_eq_some' (p := Loaded k u x ∧ r₀ < 2 ^ (8 * k) ∧ c.eval (.num r₀) = some false) ()).mpr
          ⟨hx,small,back⟩
        simp only [Instr.step,ha,hb,hc,hz,ok,Option.bind_eq_bind,Option.bind_some,Option.pure_def])
      (clocks hz).1 (clocks hz).2
  obtain ⟨b,q,rfl⟩ := Cond.loop_exits hc
  refine reads ne bytes (.inl ⟨_,_,_,rfl⟩) (fun _ => rfl) (fun v hv he => ?_)
    (fun v => ⟨w₀,_,make v w₀ x₀ s₀ hx₀ hs⟩)
  obtain ⟨n,rfl⟩ : ∃ n, v = .num n := by cases v <;> simp [Cond.eval] at he ⊢
  obtain ⟨s₁,hz⟩ := Cond.loop_leaves hc he
  exact ⟨_,make _ _ n s₁ (Nat.mod_eq_of_lt (len ▸ hv.small)).symm hz⟩

private theorem atomic {sem w k d' a xs body p pos} {q}
    (geo : Fit P)
    (line : (P.env t).code[s.pc]? = some (g,.casSpin sem w k d' a xs body p pos))
    (guard : g.eval (P.env t) s = some true) (hf : s.fault = false)
    (ok : PollLine P.space (P.env t) (.casSpin sem w k d' a xs body p pos))
    (h : Instr.step (P.env t) s (.casSpin sem w k d' a xs body p pos) q = some (r,z)) :
    Action P (P.env t) s M N := by
  have proper := (geo.nodup t s r z (by
    unfold Valid
    rw [line]
    exact ⟨q,by simp [step,hf,guard,h]⟩)).1
  obtain ⟨_,w₀,x₀,r₀⟩ := q
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨y,ha,fp,hb,ys,hs,c,hc,_,hg,s₀,hi,rfl,rfl⟩ := h
  have hg := (Option.guard_eq_some' _).mp hg
  obtain ⟨b,x,pair⟩ := List.length_eq_two.mp hg.1
  obtain ⟨_,⟨hx₀,small,back⟩,still⟩ := hg
  obtain ⟨e,m,rfl⟩ := Cond.loop_exits hc
  obtain ⟨hw,hk⟩ := ok
  obtain ⟨len,data⟩ := geo.bytes hb
  have bytes (l) (hl : l ∈ fp) : Byte P l :=
    ⟨(data l hl).1,hw _ _ hb l hl,(data l hl).2⟩
  have nd : fp.Nodup := proper _ List.mem_cons_self rfl
  have inside := geo.aligned t _ _ _ _ _ _ _ _ _ _ (List.mem_of_getElem? line) _ _ hb
  rw [pair] at still
  have make (v u : Val) (n : Nat) (z' : TState R) (hx : Loaded k u n) (hz : iter (P.env t) s d' body n = some z') :=
    polled (P := P) (z := z'.adv) (x := .rmw sem (.cas [b,x] k (.exits e m pos)) (some .ret) v)
      (y := .rmw sem (.atom .cas [b,x] k) (some (.wait (.exits e m pos))) u) line guard hf bytes (v,u,n,r₀)
      (by
        have ok := (Option.guard_eq_some' (p := [b,x].length = 2 ∧ (Loaded k u n ∧ r₀ < 2 ^ (8 * k) ∧
          (Cond.exits e m pos).eval (.num r₀) = some false) ∧ ([b,x].head? = [b,x].getLast? ∨
          [b,x].head?.any fun b => (Cond.exits e m pos).eval (.num b) == some true)) ()).mpr ⟨rfl,⟨hx,small,back⟩,still⟩
        simp only [Instr.step,ha,hb,hs,pair,hc,hz,ok,Option.bind_eq_bind,Option.bind_some,Option.pure_def])
      (clocks hz).1 (clocks hz).2
  refine cas (sem := sem) nd len bytes inside hk (by simpa using still) (fun v hv he => ?_)
    (fun v => ⟨w₀,_,make v w₀ x₀ s₀ hx₀ hi⟩)
  obtain ⟨n,rfl⟩ : ∃ n, v = .num n := by cases v <;> simp [Cond.eval] at he ⊢
  obtain ⟨s₁,hz⟩ := Cond.loop_leaves hc he
  exact ⟨_,make _ _ n s₁ (Nat.mod_eq_of_lt (len ▸ hv.small)).symm hz⟩

theorem act (geo : Fit P)
    (active : PollAt (P.env t) s) : Action P (P.env t) s M N := by
  obtain ⟨g,i,line,guard,mask,dep,r,z,h⟩ := active
  have ok := geo.polls t g i (List.mem_of_getElem? line)
  unfold Valid at h
  rw [line] at h
  obtain ⟨q,h⟩ := h
  simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',guard,
    Option.some.injEq] at h
  obtain ⟨_,hf,_,rfl,h⟩ := h
  unfold independent at dep
  rw [mask] at dep
  split at dep
  · exact wait geo line guard hf ok h
  · exact spin geo line guard hf ok h
  · exact atomic geo line guard hf ok h
  · cases dep

end Poll

/-! ## Scheduling a batch of polls

Try active threads in order. A returning poll runs at the initial cut,
dropping tentative attempts. Otherwise each thread takes its first
stage, and all blocked stages are checked at the same final memory. -/

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R}

private theorem schedule {M N : Mem L}  (keep : Poll.Keeps P M N)
    (a : Cut P) (xs : List Th) (nd : xs.Nodup)
    (act : ∀ t ∈ xs, ∀ O : Mem L,
      Poll.Action P (P.env t) (a.s t) M O) :
    (∃ t ∈ xs, ∃ r z, Polled P (P.env t) (a.s t) r z ∧ Serial P.space M r) ∨
    ∃ (r : Th → StepOut L) (z : Th → TState R),
      let es := xs.flatMap fun t => beforeStage (r t) 1
      let F := es.foldl Effect.advance N
      Scan P.space N es ∧ Poll.Keeps P M F ∧
      ∀ t ∈ xs, Polled P (P.env t) (a.s t) (r t) (z t) ∧
        ∀ Z, Poll.Published P F Z → Stalled P.space Z (r t) 1 := by
  induction xs generalizing N with
  | nil => exact .inr ⟨fun _ => ⟨[],[]⟩,a.s,trivial,keep,by simp⟩
  | cons t ts ih =>
    obtain ⟨ht,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp act
    rcases head N with yes | ⟨b,u,hb,scan,pres,stuck⟩
    · exact .inl ⟨t,.head _,yes⟩
    rcases ih (keep.trans pres) nd tail with ⟨v,hv,h⟩ | ⟨r,z,sc,fk,rest⟩
    · exact .inl ⟨v,List.mem_cons_of_mem _ hv,h⟩
    let recAt (i) := if i = t then b else r i
    let Z (i) := if i = t then u else z i
    have ne (i) (hi : i ∈ ts) : i ≠ t := by rintro rfl; exact ht hi
    have he : ts.flatMap (fun i => beforeStage (recAt i) 1) =
        ts.flatMap (fun i => beforeStage (r i) 1) :=
      List.flatMap_congr fun i hi => by simp [recAt,ne i hi]
    right
    refine ⟨recAt,Z,?_⟩
    rw [List.flatMap_cons,he,show recAt t = b from ite_eq_left rfl]
    simp only [List.foldl_append]
    refine ⟨scan.append sc,fk,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with ei | hi
    · subst i
      rw [show recAt t = b from ite_eq_left rfl,show Z t = u from ite_eq_left rfl]
      exact ⟨hb,stuck _ fk⟩
    · rw [show recAt i = r i from ite_eq_right (ne i hi),show Z i = z i from ite_eq_right (ne i hi)]
      exact rest _ hi

theorem poll_batch (geo : Fit P)
    {M : Mem L}  (a : Cut P) (xs : List Th) (nd : xs.Nodup)
    (active : ∀ t ∈ xs, PollAt (P.env t) (a.s t)) :
    (∃ t ∈ xs, ∃ r z, Polled P (P.env t) (a.s t) r z ∧ Serial P.space M r) ∨
    ∃ (r : Th → StepOut L) (z : Th → TState R),
      let es := xs.flatMap fun t => beforeStage (r t) 1
      let N := es.foldl Effect.advance M
      Scan P.space M es ∧ (∀ l, ¬Byte P l → N l = M l) ∧
      ∀ t ∈ xs, Polled P (P.env t) (a.s t) (r t) (z t) ∧
        ∀ Z, Poll.Published P N Z → Stalled P.space Z (r t) 1 := by
  have choices (t) (ht : t ∈ xs) (N : Mem L)  :
      Poll.Action P (P.env t) (a.s t) M N := by
    exact Poll.act (t := t) geo (active _ ht)
  rcases schedule Poll.Keeps.refl a xs nd choices with h | ⟨r,z,scan,keep,all⟩
  · exact .inl h
  · exact .inr ⟨r,z,scan,keep.other,all⟩

end Lachesis.Exist
