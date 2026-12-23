import Proofs.Snapshot.Fp8Gemm.Valid.Shapes
import Proofs.Snapshot.Fp8Gemm.Output.Origin
import Proofs.Snapshot.Fp8Gemm.Defined.Undefined

/-! # Every access of the kernel has a shape

The operand of each barrier instruction is a word below byte 344 of some CTA; each copy moves data and signals such a
word. -/
namespace Lachesis.Gemm.Valid
open Front Project Flow Warp Traffic Output

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem copies : program.body.all (fun l => match l.2 with
    | .cpBulk (.sp .global) .. => true
    | .cpBulk .cluster (.sp .global) _ _ (.tile [_]) (some _) _ true => true
    | .cpBulk .. => false
    | _ => true) = true := by by_reduction

section
variable {ℓ : KLaunch} {a b c k : Nat} {u : Fin ℓ.nctas} {t : Fin ℓ.nthreads} {rs : List (StepOut Loc)}
  (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
  (start : x.st 0 = (ℓ.env program u t).start) (le : k ≤ rs.length) {r : StepOut Loc} {z : State}
local notation "E" => ℓ.env program u t
local notation "S" => x.st k

/-- The instructions of an allocator. -/
def allocates : Instr Nat → Bool | .alloc .. | .dealloc .. | .relinquish => true | _ => false

/-- A barrier's word below byte 344. -/
def Small (l : List Loc) : Prop := ∃ c off, off ≤ 336 ∧ l = bytes c off 8

variable {a' n tx : Src Nat} {g : Guard Nat} {l : List Loc} {y : Nat}
include h start le

theorem arrived {o sp d} (site : program.body[(S).pc]? = some (g,.arrive o sp d a' n tx)) (on : g.eval E S = some true)
    (val : (S).val E a' = some y) (bar : (E).mbar sp y = some l) : Small l := by
  have hr := h.rank_lt u
  have shape := List.all_eq_true.mp Defined.Access.shaped _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
  cases g with
  | some q =>
    have pc := beq_iff_eq.mp shape
    have code := site
    rw [pc,armSite] at code
    cases code
    obtain ⟨lt,i,hi,reg⟩ := armed h x start le pc on
    have ha : (S).val E (.disp 631 32 0) = some (base (t.val%32) (208+8*i)) := by
      rw [TState.val,reg]
      change some (ofInt 32 ((base (t.val%32) (208+8*i) : Int) + 0)) = _
      rw [Int.add_zero,represent lt (by omega)]
    cases val.symm.trans ha
    rw [h.barrier layout (.there _ lt) (by omega) (by omega)] at bar
    exact ⟨_,_,by omega,(Option.some.inj bar).symm⟩
  | none =>
  obtain ⟨ns,vals,ok⟩ := Traffic.placed h x start le site (by simp [inspect])
  obtain ⟨v,w,z,ha,hn,ht,rfl⟩ := mapM_three vals
  cases val.symm.trans ha
  simp only [profile,postAt,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨rfl,ok⟩ := ok
  have spot : ∃ r < 4, ∃ off, off ≤ 336 ∧ off % 8 = 0 ∧ y = base r off ∧
      ([419,447,503].contains (S).pc → r = ℓ.clusters.rank u) := by
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,credit,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,
      or_false,in_slots] at ok ⊢
    rcases ok with ((((⟨⟨p,i,hi,rfl⟩,-⟩|⟨⟨p,i,hi,rfl⟩,-⟩)|⟨⟨p,i,hi,rfl⟩,-⟩)|⟨⟨p,i,hi,rfl⟩,-⟩)|⟨⟨p,rfl⟩,-⟩)|⟨⟨p,i,hi,rfl⟩,-⟩
    · exact ⟨0,by decide,_,by omega,by omega,rfl,by omega⟩
    · exact ⟨_,hr,_,by omega,by omega,rfl,fun _ => rfl⟩
    · exact ⟨_,hr,_,by omega,by omega,rfl,fun _ => rfl⟩
    · exact ⟨0,by decide,_,by omega,by omega,rfl,by omega⟩
    · exact ⟨_,Nat.xor_lt_two_pow (n := 2) hr (by decide),_,by omega,by omega,rfl,by omega⟩
    exact ⟨_,by omega,_,by omega,by omega,rfl,by omega⟩
  obtain ⟨r,hr,off,room,al,rfl,own⟩ := spot
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at shape
  rcases shape with rfl|⟨rfl,mine⟩
  · rw [h.barrier layout (.there _ hr) (by omega) al] at bar
    exact ⟨_,_,room,(Option.some.inj bar).symm⟩
  rw [own mine,h.barrier layout .here (by omega) al] at bar
  exact ⟨_,_,room,(Option.some.inj bar).symm⟩

theorem shaped_site {i : Instr Nat} (site : program.body[(S).pc]? = some (g,i)) (on : g.eval E S = some true) (run : Took E S i r z)
    (away : allocates i = false) : Shaped r := by
  have known := List.all_eq_true.mp usual _ (List.mem_of_getElem? site)
  by_cases no : aimed i = false
  · exact simple (t := (u,t)) known run no
  have hr := h.rank_lt u
  have small {c off : Nat} (hi : off ≤ 336) {l : List Loc} (eq : some (bytes c off 8) = some l) : Small l :=
    ⟨c,off,hi,(Option.some.inj eq).symm⟩
  have Small.shape {l : List Loc} (s : Small l) {R : Type} {p : Perf} {op : Op R p} (step : counts op = true := by rfl) : Shape ⟨l,op⟩ := by
    obtain ⟨_,_,hi,eq⟩ := s; exact .mbar hi step eq
  cases i <;> try cases no rfl
  case alloc | dealloc | relinquish => cases away
  case mbInit a n =>
    obtain ⟨ns,vals,ok⟩ := Traffic.placed h x start le site (by cases g <;> simp [inspect])
    obtain ⟨v,m,ha,hn,rfl⟩ := mapM_two (a := a) (b := n) (f := (S).val E) (xs := ns) (by rcases g with _|⟨_,_⟩ <;> exact vals)
    obtain ⟨off,rfl,rfl,hi,al,hp⟩ := init_spec ok
    obtain ⟨_,step⟩ := run
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨y,hy,l,bar,_,_,_,_,rfl,_⟩ := step
    obtain rfl := Option.some.inj (ha.symm.trans hy)
    rw [h.barrier layout .here (show off+8 ≤ 230400 by omega) al] at bar
    exact ⟨one (Small.shape (small hi bar)),fun _ h => by cases h⟩
  case arrive o sp d a n tx =>
    obtain ⟨⟨_,_⟩,step⟩ := run
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨y,hy,l,hl,_,_,_,_,_,_,rfl,_⟩ := step
    exact ⟨one (Small.shape (arrived h x start le site on hy hl)),fun _ h => by cases h⟩
  case waitLoop o sc d a ph q body p pos hint =>
    obtain ⟨ns,vals,ok⟩ := Traffic.placed h x start le site (by cases g <;> simp [inspect])
    obtain ⟨v,ha,rfl⟩ := mapM_one (a := a) (f := (S).val E) (xs := ns) (by rcases g with _|⟨_,_⟩ <;> exact vals)
    obtain ⟨off,rfl,hi,al⟩ := query (p := (S).pc) (r := ℓ.clusters.rank u) (v := v) ok
    obtain ⟨⟨_,_⟩,step⟩ := run
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨y,hy,l,bar,_,_,_,_,_,_,_,_,rfl,_⟩ := step
    obtain rfl := Option.some.inj (ha.symm.trans hy)
    rw [h.barrier layout .here (show off+8 ≤ 230400 by omega) al] at bar
    refine ⟨fun st hs => ?_,fun _ h => by cases h⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> exact one (Small.shape (small hi bar)) _ (List.mem_singleton_self _)
  case commit addr cm =>
    obtain ⟨ns,vals,ok⟩ := Traffic.placed h x start le site (by cases g <;> simp [inspect])
    obtain ⟨v,ha,rfl⟩ := mapM_one (a := addr) (f := (S).val E) (xs := ns) (by rcases g with _|⟨_,_⟩ <;> exact vals)
    have spot : ∃ off ≤ 336, off%8 = 0 ∧ v = base (ℓ.clusters.rank u) off := by
      simp only [profile,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,in_slots] at ok
      rcases ok with ⟨-,i,hi,rfl⟩|⟨-,i,hi,rfl⟩ <;> exact ⟨_,by omega,by omega,rfl⟩
    obtain ⟨off,hi,al,rfl⟩ := spot
    obtain ⟨_,step⟩ := run
    simp only [Instr.step,ha,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,us,hus,rfl,_⟩ := step
    refine ⟨fun st hs a ha => ?_,fun w hw a ha => ?_⟩
    · cases List.mem_singleton.mp hs
      simp at ha
    obtain ⟨⟨⟨dw,ad⟩,_⟩,mem,eq⟩ := mapM_mem hus _ hw
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq
    obtain ⟨_,send,_,bar,rfl⟩ := eq
    cases List.mem_singleton.mp ha
    obtain ⟨rfl,q,hq,rfl⟩ := delivered h (List.of_mem_zip mem).1 hr (by omega) send
    rw [h.barrier layout (.there q hq) (by omega) al] at bar
    exact ⟨Small.shape (small hi bar),nofun⟩
  case tryCancel a m f =>
    obtain ⟨ns,vals,ok⟩ := Traffic.placed h x start le site (by cases g <;> simp [inspect])
    obtain ⟨v,n,ha,hb,rfl⟩ := mapM_two (a := a) (b := m) (f := (S).val E) (xs := ns) (by rcases g with _|⟨_,_⟩ <;> exact vals)
    have ok : ((S).pc == 752 && (List.range 2).any fun k => v == base (ℓ.clusters.rank u) (352+16*k) && n == base (ℓ.clusters.rank u) (208+8*k)) = true := ok
    simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,List.mem_range] at ok
    obtain ⟨hp,i,hi,rfl,rfl⟩ := ok
    obtain rfl : f = true := by
      have := List.all_eq_true.mp classified _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
      cases f
      · exact absurd this Bool.false_ne_true
      rfl
    obtain ⟨raw,_,_,_,_,rfl⟩ := (h.cancel (u := u) (t := t.val) (off := 352+16*i) (mb := 208+8*i) layout rfl (by omega) (by omega)
      (by omega) (by omega)).2 _ _ (asCancel run ha hb)
    refine ⟨fun st hs a ha => ?_,fun w hw a ha => ?_⟩
    · cases List.mem_singleton.mp hs
      simp at ha
    have part {v : Nat} {y : Val} (m : a ∈ copy v (352+16*i) (208+8*i) raw y) : Member (copy v (352+16*i) (208+8*i) raw y) a := by
      simp only [copy,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact ⟨.plain rfl,nofun⟩
      exact ⟨.mbar (by omega) rfl rfl,nofun⟩
    simp only [sent,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> exact part ha
  case cpBulk dw sw dst src sz mb cm f =>
    have form := List.all_eq_true.mp copies _ (List.mem_of_getElem? site)
    replace form : dw = .sp .global ∨ dw = .cluster ∧ sw = .sp .global ∧ (∃ cs, sz = .tile [cs]) ∧ mb.isSome ∧ f = true := by
      dsimp only at form
      split at form <;> rename_i eq
      · cases eq; exact .inl rfl
      · cases eq; exact .inr ⟨rfl,rfl,⟨_,rfl⟩,rfl,rfl⟩
      · cases form
      exact (eq _ _ _ _ _ _ _ _ rfl).elim
    rcases form with rfl|⟨rfl,rfl,⟨cs,rfl⟩,yes,rfl⟩
    · obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := ship h x start le site run
      refine ⟨fun st hs a ha => ?_,fun w hw a ha => ?_⟩
      · cases List.mem_singleton.mp hs
        simp at ha
      cases List.mem_singleton.mp hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · exact ⟨.plain rfl,nofun⟩
      exact ⟨.plain rfl,fun s e => by cases e; exact ⟨_,rfl,rfl,rfl⟩⟩
    obtain ⟨mb,rfl⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨_,d,i,hi,_,_,_,_,_,own,_,units⟩ := boxAt h x start le site run
    refine ⟨fun st hs a ha => ?_,fun w hw a ha => ?_⟩
    · rw [own] at hs
      cases List.mem_singleton.mp hs
      simp at ha
    obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨q,_,_,_,_,_,_,_,_,rfl,_⟩ := units m _ hm
    simp only [List.nil_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with (rfl|rfl|rfl)|ha
    · exact ⟨.plain rfl,nofun⟩
    · exact ⟨.plain rfl,fun s e => by cases e; exact ⟨_,rfl,rfl,rfl⟩⟩
    · exact ⟨.mbar (by omega) rfl rfl,nofun⟩
    split at ha
    · cases ha
    cases List.mem_singleton.mp ha
    exact ⟨.plain rfl,nofun⟩

end

section
variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G}

theorem plain_mapR {R R' : Type} {p : Perf} (op : Op R p) (f : R → R') : plain (op.mapR f) = plain op := by
  cases op with
  | read _ u _ => cases u with
    | feed o => cases o <;> rfl
    | _ => rfl
  | _ => rfl

theorem Shape.mapR {R R' : Type} {p : Perf} {fp : List Loc} {op : Op R p} (f : R → R') :
    Shape (⟨fp,op.mapR f⟩ : Access Loc R' p) ↔ Shape (⟨fp,op⟩ : Access Loc R p) := by
  have step : counts (op.mapR f) = counts op := by
    cases op with
    | rmw _ u _ _ => cases u <;> rfl
    | _ => rfl
  constructor <;> rintro (hp|⟨hi,st,fp⟩|⟨far,fp⟩|m)
  · exact .plain ((plain_mapR op f).symm.trans hp)
  · exact .mbar hi (step.symm.trans st) fp
  · exact .word far fp
  · exact .cell m
  · exact .plain ((plain_mapR op f).trans hp)
  · exact .mbar hi (step.trans st) fp
  · exact .word far fp
  exact .cell m

theorem first (u : Nat) : Loc.cell u 0 0 ∈ Grant.cells u := mem_rectangle.mpr ⟨0,Nat.zero_lt_succ _,0,Nat.zero_lt_succ _,rfl⟩

attribute [local irreducible] Grant.cells

/-- **Every access of the kernel has a shape.** -/
theorem shaped (w : Output.Whole v) (zero : Defined.Handle v) {t : Thread ℓ} {k : Nat} {r : StepOut Loc} (row : (runs t)[k]? = some r) : Shaped r := by
  by_cases ne : r = ⟨[],[]⟩
  · subst ne; exact ⟨(by rintro _ h; cases h),(by rintro _ h; cases h)⟩
  have live := (List.getElem?_eq_some_iff.mp row).1
  have valid := w.real t row
  obtain ⟨W,_⟩ := Shared.Whole.grant w
  obtain ⟨start,g,i,site,facts⟩ := stepFacts valid
  have site : program.body[((v.run t).st k).pc]? = some (g,i) := site
  have on : g.eval (Prog.env (ℓ.prog program) t) ((v.run t).st k) = some true := by
    cases e : g.eval (Prog.env (ℓ.prog program) t) ((v.run t).st k) with
    | none => simp [Valid,show (Prog.env (ℓ.prog program) t).code[((v.run t).st k).pc]? = some (g,i) from site,step,e] at valid
    | some on =>
    cases on with
    | true => rfl
    | false => exact (ne ((skip (e := Prog.env (ℓ.prog program) t) site e start).2 _ _ valid).1).elim
  have run := took (e := Prog.env (ℓ.prog program) t) site on start valid
  cases own : allocates i with
  | false => exact shaped_site h (v.run t) (v.start t) live.le site on run own
  | true =>
  have cell {u : Nat} {op : Op Empty .thread} {cs : List Loc} : Shape (⟨Grant.cells u ++ cs,op⟩ : Access Loc Empty .thread) :=
    .cell (List.mem_append_left _ (first u))
  have lists {own : List (List (Ev Loc))} (h : ∀ st ∈ own, ∀ a, .acc a ∈ st → Shape a) : Shaped ⟨own,[]⟩ := ⟨h,fun _ h => by cases h⟩
  have alone {x : Nat} {i : Offers} : Shaped ⟨[[meetEv (Prog.env (ℓ.prog program) t) ((v.run t).st k) x i]],[]⟩ :=
    lists fun st hs a ha => by cases List.mem_singleton.mp hs; simp [meetEv] at ha
  have sync {x : Nat} {mt : Meet} : ∀ st ∈ syncEvs (Prog.env (ℓ.prog program) t) ((v.run t).st k) x false mt, ∀ a, .acc a ∈ st → Shape a := by
    intro st hs a ha
    simp only [syncEvs,meetEv,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> simp at ha <;> subst ha <;> exact .word rfl rfl
  have single {x : Access Loc Empty .thread} (s : Shape x) : ∀ a, .acc a ∈ [Ev.acc x] → Shape a := one s _ (List.mem_singleton_self _)
  have close {m : Nat} {lead : Bool} {own : List (Ev Loc)} {done : Cond} {blk : Bool} {w : Val} (ok : ∀ a, .acc a ∈ own → Shape a) :
      ∀ st ∈ Grant.closing m lead own done blk w, ∀ a, .acc a ∈ st → Shape a := by
    intro st hs
    rcases List.mem_append.mp hs with hs|hs
    · split at hs
      · cases List.mem_singleton.mp hs; exact ok
      cases hs
    split at hs
    · cases List.mem_singleton.mp hs; exact single (.word rfl rfl)
    cases hs
  have spot := List.all_eq_true.mp Defined.sites _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
  clear facts
  cases i <;> try exact absurd own Bool.false_ne_true
  case alloc =>
    rcases Grant.clean v W row ne (beq_iff_eq.mp spot) with ⟨⟨_,rfl⟩,_⟩|⟨mt,mid,_,given,rfl,_⟩
    · exact alone
    refine lists fun st hs => (List.mem_append.mp hs).elim (sync st) fun hs => (List.mem_append.mp hs).elim (fun hs => ?_) fun hs => ?_
    · split at given
      swap; · subst given; cases hs
      cases given with
      | even _ more tail =>
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
        rcases hs with ((rfl|rfl|rfl|rfl|rfl|rfl)|hs)|rfl
        · exact single (.word rfl rfl)
        · exact single (.word rfl rfl)
        · exact single cell
        · exact single (.word rfl rfl)
        · exact single (.word rfl rfl)
        · exact single (.plain rfl)
        · rcases tail with rfl|rfl
          · cases hs
          cases List.mem_singleton.mp hs
          exact single (.word rfl rfl)
        exact single (.word rfl rfl)
      | odd =>
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
        rcases hs with rfl|rfl|rfl|rfl
        · exact single (.word rfl rfl)
        · exact single (.plain rfl)
        · exact single (.word rfl rfl)
        exact single (.word rfl rfl)
    cases List.mem_singleton.mp hs
    exact single (.word rfl rfl)
  case relinquish =>
    rcases Grant.quits h run with ⟨⟨_,rfl⟩,_⟩|⟨_,_,_,_,rfl,_⟩
    · exact alone
    exact lists fun st hs => (List.mem_append.mp hs).elim (sync st) (close (single (.word rfl rfl)) st)
  case dealloc x n _ =>
    have pc := beq_iff_eq.mp spot
    have line : some (g,Instr.dealloc x n) = _ := site.symm.trans (pc ▸ Defined.Mma.frees)
    cases line
    have addr : ((v.run t).st k).val (Prog.env (ℓ.prog program) t) (.reg 683) = some 0 := (zero t k live.le).1 (by omega) (by omega)
    have cols : ((v.run t).st k).val (Prog.env (ℓ.prog program) t) (.reg 904) = some 512 :=
      (v.run t).calculate (xs := [512]) (v.start t) rfl live.le Defined.Mma.kept Defined.Mma.size (by omega) pc.le (fun _ _ _ => rfl)
    rcases Grant.freed h addr cols run with ⟨⟨_,rfl⟩,_⟩|⟨_,_,_,_,_,rfl,_⟩
    · exact alone
    refine lists fun st hs => (List.mem_append.mp hs).elim (sync st) (close (fun a ha => ?_) st)
    simp only [Grant.free,List.mem_cons,List.not_mem_nil,or_false,Ev.acc.injEq] at ha
    rcases ha with rfl|rfl
    · exact .word rfl rfl
    exact .cell (first t.1)

end
end Lachesis.Gemm.Valid
