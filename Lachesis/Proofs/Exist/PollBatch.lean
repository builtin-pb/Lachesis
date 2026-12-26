import Proofs.Exist.PollAction
import Proofs.Kit.Step
import Proofs.Exist.Meetings

/-!
# Returning and stalled polls

Only the last value is loaded into registers. A parity wait runs the same exit computations regardless of which object
answered it. A poll's step has no premise on the values its two reads return.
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
private theorem loop_clocks {d x body} : ((iter env s d body x).getD s).meets = s.meets ∧ ((iter env s d body x).getD s).clu = s.clu := by
  cases h : iter env s d body x with
  | none => exact ⟨rfl,rfl⟩
  | some => exact clocks (s := s.set d x) h

/-- What a poll's two reads are told. -/
private def heard (v w : Val) : Told := ⟨fun | 0 => v | _ => w,fun _ _ => v,fun _ => none⟩

omit [DecidableEq L] in
private theorem polled {fp} {x y : Op Empty .thread}
    (line : env.code[s.pc]? = some (g,i)) (guard : g.eval env s = some true)
    (bytes : ∀ l ∈ fp, Byte P l)
    {told : Told} {pick : Pick}
    (h : Instr.step env s told pick i = some (⟨[[.acc ⟨fp,x⟩],[.acc ⟨fp,y⟩]],[]⟩,z))
    (hm : z.meets = s.meets) (hc : z.clu = s.clu) :
    Polled P env s ⟨[[.acc ⟨fp,x⟩],[.acc ⟨fp,y⟩]],[]⟩ z := by
  refine ⟨?_,hm,hc,rfl,?_⟩
  · unfold Valid
    rw [line]
    exact ⟨told,pick,by simp [step,guard,h]⟩
  · intro e he
    simp only [List.flatten_cons,List.flatten_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> exact ⟨_,rfl,bytes⟩

variable [Fintype Th] [DecidableEq Cta] [DecidableEq Clu]

private theorem wait {o sc d' a ph u body p pos hint told pick}
    (geo : Basis P)
    (line : (P.env t).code[s.pc]? = some (g,.waitLoop o sc d' a ph u body p pos hint))
    (guard : g.eval (P.env t) s = some true)
    (ok : PollBytes P.space (P.env t) (.sp .shared) 8)
    (h : Instr.step (P.env t) s told pick (.waitLoop o sc d' a ph u body p pos hint) = some (r,z)) :
    Action P (P.env t) s M N := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨a',ha,fp,hb,_,hh,z',hz,_,he,x,hx,rfl,rfl⟩ := h
  obtain ⟨len,data⟩ := geo.bytes hb
  have bytes (l) (hl : l ∈ fp) : Byte P l :=
    ⟨(data l hl).1,ok _ _ hb l hl,(data l hl).2⟩
  have ne : fp ≠ [] := by intro h; simp [h] at len
  have hm := clocks hz
  suffices make : ∀ v w, ∃ z, Polled P (P.env t) s ⟨[[.acc ⟨fp,.read (.strong .relaxed sc) (.test (.parity (ph.odd x))) v⟩],
      [.acc ⟨fp,.read (.strong o sc) (.wait (.parity (ph.odd x))) w⟩]],[]⟩ z from
    reads ne bytes (.inr ⟨_,t,a',rfl,hb⟩) (fun _ => rfl) make
  intro v w
  refine ⟨z'.adv,polled line guard bytes (told := heard v w) (pick := pick) ?_ hm.1 hm.2⟩
  have hy := (Option.guard_eq_some' ()).mpr he
  simp only [Instr.step,ha,hb,hh,hz,hx,hy,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

private theorem spin {sem w k d' a body p pos told pick}
    (geo : Basis P)
    (line : (P.env t).code[s.pc]? = some (g,.spin sem w k d' a body p pos))
    (guard : g.eval (P.env t) s = some true)
    (ok : PollLine P.space (P.env t) (.spin sem w k d' a body p pos))
    (h : Instr.step (P.env t) s told pick (.spin sem w k d' a body p pos) = some (r,z)) :
    Action P (P.env t) s M N := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨y,ha,fp,hb,c,hc,_,hg,rfl,rfl⟩ := h
  obtain ⟨len,data⟩ := geo.bytes hb
  obtain ⟨hw,hk⟩ := ok
  have bytes (l) (hl : l ∈ fp) : Byte P l :=
    ⟨(data l hl).1,hw _ _ hb l hl,(data l hl).2⟩
  have ne : fp ≠ [] := by intro h; simp [h] at len; omega
  have make (v u : Val) : ∃ z, Polled P (P.env t) s
      ⟨[[.acc ⟨fp,.read sem (.test c) v⟩],[.acc ⟨fp,.read sem (.wait c) u⟩]],[]⟩ z :=
    ⟨((iter (P.env t) s d' body (u.loaded k (pick.num 1))).getD s).adv,polled line guard bytes (told := heard v u) (pick := pick)
      (by simp only [Instr.step,ha,hb,hc,hg,Option.bind_eq_bind,Option.bind_some,Option.pure_def]; rfl) loop_clocks.1 loop_clocks.2⟩
  obtain ⟨b,q,rfl⟩ := Cond.loop_exits hc
  exact reads ne bytes (.inl ⟨_,_,_,rfl⟩) (fun _ => rfl) make

private theorem atomic {sem w k d' a xs body p pos told pick}
    (geo : Basis P)
    (line : (P.env t).code[s.pc]? = some (g,.casSpin sem w k d' a xs body p pos))
    (guard : g.eval (P.env t) s = some true)
    (ok : PollLine P.space (P.env t) (.casSpin sem w k d' a xs body p pos))
    (h : Instr.step (P.env t) s told pick (.casSpin sem w k d' a xs body p pos) = some (r,z)) :
    Action P (P.env t) s M N := by
  have proper := (geo.nodup t s r z (by
    unfold Valid
    rw [line]
    exact ⟨told,pick,by simp [step,guard,h]⟩)).1
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨y,ha,fp,hb,ys,hs,c,hc,_,hg,rfl,rfl⟩ := h
  obtain ⟨two,-,still⟩ := (Option.guard_eq_some' _).mp hg
  obtain ⟨b,x,pair⟩ := List.length_eq_two.mp two
  obtain ⟨e,m,rfl⟩ := Cond.loop_exits hc
  obtain ⟨hw,hk⟩ := ok
  obtain ⟨len,data⟩ := geo.bytes hb
  have bytes (l) (hl : l ∈ fp) : Byte P l :=
    ⟨(data l hl).1,hw _ _ hb l hl,(data l hl).2⟩
  have nd : fp.Nodup := proper _ List.mem_cons_self rfl
  have inside := geo.aligned t _ _ _ _ _ _ _ _ _ _ (List.mem_of_getElem? line) _ _ hb
  rw [pair] at still hg
  have make (v u : Val) : ∃ z, Polled P (P.env t) s
      ⟨[[.acc ⟨fp,.rmw sem (.cas [b,x] k (.exits e m pos)) (some .ret) v⟩],
        [.acc ⟨fp,.rmw sem (.atom .cas [b,x] k) (some (.wait (.exits e m pos))) u⟩]],[]⟩ z :=
    ⟨((iter (P.env t) s d' body (u.loaded k (pick.num 1))).getD s).adv,polled line guard bytes (told := heard v u) (pick := pick)
      (by simp only [Instr.step,ha,hb,hs,pair,hc,hg,Option.bind_eq_bind,Option.bind_some,Option.pure_def]; rfl)
      loop_clocks.1 loop_clocks.2⟩
  exact cas (sem := sem) nd len bytes inside hk (by simpa using still) make

theorem act (geo : Basis P)
    (active : PollAt (P.env t) s) : Action P (P.env t) s M N := by
  obtain ⟨g,i,line,guard,mask,dep,r,z,h⟩ := active
  have ok := geo.polls t g i (List.mem_of_getElem? line)
  unfold Valid at h
  rw [line] at h
  obtain ⟨_,_,h⟩ := h
  simp only [step,guard,Option.bind_eq_bind,Option.bind_some,ite_true] at h
  unfold independent at dep
  rw [mask] at dep
  split at dep
  · exact wait geo line guard ok h
  · exact spin geo line guard ok h
  · exact atomic geo line guard ok h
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

theorem poll_batch (geo : Basis P)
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
