import Proofs.Snapshot.Fp8Gemm.Cells.Fill
import Proofs.Snapshot.Fp8Gemm.Shared.Words

/-! # The history of a CTA's allocator

An allocator is taken once whole, relinquished once and freed once, in that order. So each step finds the state it needs,
and a finished kernel holds nothing. -/
namespace Lachesis.Gemm.Cells
open Front Project Flow Reader Warp Prologue Grant Named

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- The three steps of an allocator, in order. -/
inductive Step3 (v : View h runs G) (u : Fin ℓ.nctas) : Nat → E → Prop
  | take {t : Thread ℓ} {k sg : Nat} {e : E} {y : Val} (zero : t.2.val = 0) (even : ℓ.clusters.rank t.1 % 2 = 0) (pair : u = t.1 ∨ u.val = mate ℓ t.1)
      (live : k < (runs t).length) (pc : ((v.run t).st k).pc = 813) (early : sg = if u = t.1 then 2 else 3)
      (name : v.name e = .own t k sg 0) (ev : G.ev e = .own t (t,k) sg (.acc ⟨[.alloc u],.rmw .weak (.alloc 0 16) (some (.wait (.room 16))) y⟩)) : Step3 v u 0 e
  | quit {t : Thread ℓ} {k : Nat} {e : E} {y : Val} (cta : t.1 = u) (zero : t.2.val = 0) (live : k < (runs t).length) (pc : ((v.run t).st k).pc = 1026)
      (name : v.name e = .own t k 2 0) (ev : G.ev e = .own t (t,k) 2 (.acc ⟨[.alloc u],.rmw .weak .relinquish none y⟩)) : Step3 v u 1 e
  | free {t : Thread ℓ} {k : Nat} {e : E} {y : Val} (cta : t.1 = u) (zero : t.2.val = 0) (live : k < (runs t).length) (pc : ((v.run t).st k).pc = 1080)
      (name : v.name e = .own t k 2 0) (ev : G.ev e = .own t (t,k) 2 (.acc ⟨[.alloc u],.rmw .weak (.dealloc 0 16) none y⟩)) : Step3 v u 2 e

/-- A lane's wait for the other CTA's allocator. -/
def Peek (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (u : Nat) (e : E) : Prop :=
  ∃ t r k c y, G.ev e = .own t r k (.acc ⟨[.alloc u],.read .weak (.wait c) y⟩) ∧ (c = .relinquished ∨ c = .freed 0 16)

section
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem quits_once : Interval.check ⟨0,1026,[]⟩ program.body := by by_reduction
theorem quits_first : under anywhere 1026 1080 = true := by by_reduction
theorem frees_last : under anywhere 1080 1081 = true := by by_reduction
end

variable {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Full v win) {e f : E}

theorem mate_ne (h : Host ℓ program a b c) {u : Nat} (hu : u < ℓ.nctas) : u ≠ mate ℓ u := by
  intro eq
  have := (mate_spec h hu).2.2.2
  rw [← eq] at this
  omega

/-- A matrix load names no allocator. -/
theorem load_alone {t : Thread ℓ} {s z : State} {r : StepOut Loc} {sh : TcShape} {pk : Bool} {ds : List Nat} {x : Src Nat} {o o' home : Nat} {w : Bool}
    (hit : Touch r (.alloc home) w) (run : Took (Prog.env (ℓ.prog program) t) s (.tcLd sh pk ds x o o') r z) : False := by
  obtain ⟨c,step⟩ := run
  let e : Env Nat Loc := { Prog.env (ℓ.prog program) t with alloc := none, pair := none }
  have fp := instr_fp (show Instr.step e s (.tcLd sh pk ds x o o') c = _ from step)
  have miss : ∀ wr, ¬Placed e (.tcLd sh pk ds x o o') wr (.alloc home) := by
    rintro wr (⟨w,k,n,loc,_⟩|⟨_,he⟩|⟨_,he⟩|he|he|⟨p,pair,here⟩)
    · exact absurd (located (ℓ := ℓ) (d := program) (t := t) loc) (by simp [windowLoc])
    · cases he
    · cases he
    · cases he
    · cases he
    cases pair
  rcases hit with ⟨hs,ha,m,_⟩|⟨hu,ha,m,_⟩
  · obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := fp.meetAt miss (k := k) (j := j) (by rw [hk]; exact hj) m
    cases eq
  exact miss _ (fp.1 _ hu _ ha _ m)

/-- One change of the allocator's word of CTA `u`. -/
inductive Change (v : View h runs G) (u : Nat) (e : E) : Prop
  | grant {t : Thread ℓ} {k st b : Nat} {w : Val} (lane : t.2.val = 0) (live : k < (runs t).length)
      (pc : ((v.run t).st k).pc = 813) (even : ℓ.clusters.rank t.1 % 2 = 0)
      (fit : ∃ y, ownAt runs t k 2 0 = some (.acc ⟨[.alloc t.1],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) y⟩) ∧ y.fits b 16)
      (home : st = 2 ∧ t.1.val = u ∨ st = 3 ∧ mate ℓ t.1 = u) (pos : v.name e = .own t k st 0)
      (ev : G.ev e = .own t (t,k) st (.acc ⟨[.alloc u],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) w⟩))
  | yield {t : Thread ℓ} {k : Nat} {w : Val} (lane : t.2.val = 0) (live : k < (runs t).length)
      (pc : ((v.run t).st k).pc = 1026) (home : t.1.val = u) (pos : v.name e = .own t k 2 0)
      (ev : G.ev e = .own t (t,k) 2 (.acc ⟨[.alloc u],.rmw .weak .relinquish none w⟩))
  | free {t : Thread ℓ} {k a : Nat} {w : Val} (lane : t.2.val = 0) (live : k < (runs t).length)
      (pc : ((v.run t).st k).pc = 1080) (addr : ((v.run t).st k).val (Prog.env (ℓ.prog program) t) (.reg 683) = some a)
      (home : t.1.val = u) (pos : v.name e = .own t k 2 0)
      (ev : G.ev e = .own t (t,k) 2 (.acc ⟨[.alloc u],.rmw .weak (.dealloc a 16) none w⟩))

set_option maxRecDepth 16000 in
/-- **Every access of an allocator**, in complete and stopped runs, changes it or is a lane's wait for its peer's. -/
theorem changed (v : View h runs G) {u : Nat} (at_ : G.In e (.alloc u)) (mem : G.IsMemOp e) (init : ¬G.IsInit e) :
    Change v u e ∨ ∃ t k st c y, u = mate ℓ t.1 ∧ G.ev e = .own t (t,k) st (.acc ⟨[.alloc u],.read .weak (.wait c) y⟩) ∧
      (c = .relinquished ∨ ∃ a, c = .freed a 16 ∧ k ≤ (runs t).length ∧ ((v.run t).st k).pc = 1080 ∧
        ((v.run t).st k).val (Prog.env (ℓ.prog program) t) (.reg 683) = some a) := by
  obtain ⟨t,k,r,row,st⟩ := v.index.standing at_ mem init
  obtain ⟨w,hit⟩ := st.touch
  obtain ⟨o,site,which,run⟩ := located v (l := .alloc u) rfl row hit
  have live := (List.getElem?_eq_some_iff.mp row).1
  have ne : r ≠ ⟨[],[]⟩ := by rintro rfl; cases hit <;> contradiction
  have alone {x : Nat} {i : Offers} (hit : Touch ⟨[[meetEv (Prog.env (ℓ.prog program) t) ((v.run t).st k) x i]],[]⟩ (.alloc u) w) : False := by
    cases hit with
    | own hs ha => simp only [List.mem_singleton] at hs; subst hs; simp [meetEv] at ha
    | unit hu => cases hu
  cases which with
  | grant pc =>
    obtain ⟨b,cs,sg,x,lane,name,ev,hm,stage,_,_,own,_⟩ := allocation v row pc st.record at_ (by simp)
    have fit (lead) := (own lead).imp fun _ p => And.intro p.1 p.2.1
    cases stage with
    | own lead is =>
      obtain rfl := List.mem_singleton.mp is
      obtain rfl : u = t.1.val := by simpa [Ev.fp] using hm
      exact .inl (.grant lane live pc lead (fit lead) (.inl ⟨rfl,rfl⟩) name ev)
    | peer lead is =>
      obtain rfl := List.mem_singleton.mp is
      obtain rfl : u = mate ℓ t.1 := by simpa [Ev.fp] using hm
      exact .inl (.grant lane live pc lead (fit lead) (.inr ⟨rfl,rfl⟩) name ev)
    | take lead is =>
      obtain rfl := List.mem_singleton.mp is
      obtain ⟨_,first,fit,whole⟩ := own lead
      obtain ⟨q,hq⟩ := v.index.part.earlier ev (by rw [Exec.obj,Exec.acc?,ev]; rfl) (by rw [Exec.Reads,Exec.acc?,ev]; rfl)
        (.inr ⟨rfl,by decide⟩) first
      have ans := v.admitted.waitsSatisfied q _ (by rw [Exec.acc?,hq]; rfl) rfl
      rw [whole (fits_zero fit (by simpa [Op.answers,Op.mapR] using ans))] at hm
      simp [Ev.fp] at hm
    | look _ is | give _ is | save _ is | ask _ is | keep _ is | free _ is =>
      obtain rfl := List.mem_singleton.mp is; simp [Ev.fp,Gemm.bytes,Project.Dynamic.bytes] at hm
  | yield pc =>
    have zero := mma_warp v (by omega) (by omega) row ne
    rcases Grant.quits h run with ⟨⟨_,rfl⟩,_⟩|⟨mt,x,blk,w,rfl,_⟩
    · exact (alone hit).elim
    cases st with
    | unit _ hq => simp at hq
    | @own st j x' name ev hx hm =>
      unfold closing Grant.quit at hx
      by_cases lead : t.2.val % 32 = 0 <;> cases blk <;> rcases st with _|_|_|_|st <;> rcases j with _|_|j <;>
        simp [syncEvs,meetEv,lead] at hx <;> subst hx <;> simp [Warp.env_meet] at hm <;> subst hm <;> first
          | exact .inl (.yield (by omega) live pc rfl name ev)
          | exact .inr ⟨t,k,_,_,_,rfl,ev,.inl rfl⟩
  | free pc =>
    have cols : ((v.run t).st k).val (Prog.env (ℓ.prog program) t) (.reg 904) = some 512 :=
      (v.run t).calculate (xs := [512]) (v.start t) rfl live.le Defined.Mma.kept Defined.Mma.size (by omega) pc.le (fun _ _ _ => rfl)
    obtain ⟨a,addr⟩ : ∃ a, ((v.run t).st k).val (Prog.env (ℓ.prog program) t) (.reg 683) = some a := by
      obtain ⟨_,step⟩ := run
      cases addr : ((v.run t).st k).val (Prog.env (ℓ.prog program) t) (.reg 683) with
      | none => simp [Instr.step,addr] at step
      | some a => exact ⟨a,rfl⟩
    have zero := mma_warp v (by omega) (by omega) row ne
    rcases Grant.freed_from h addr cols run with ⟨⟨_,rfl⟩,_⟩|⟨mt,x,y,blk,w,cs,span,rfl,_⟩
    · exact (alone hit).elim
    have apart (lead : t.2.val % 32 = 0) : Loc.alloc u ∉ cs := fun mem => by
      obtain ⟨n,_,loc⟩ := mapM_mem (span lead) _ mem
      have := Warp.located (ℓ := ℓ) (d := program) (t := t) loc
      simp [Warp.windowLoc] at this
    cases st with
    | unit _ hq => simp at hq
    | @own st j x' name ev hx hm =>
      unfold closing at hx
      by_cases lead : t.2.val % 32 = 0 <;> cases blk <;> rcases st with _|_|_|_|st <;> rcases j with _|_|j <;>
        simp [syncEvs,meetEv,lead] at hx <;> subst hx <;> simp [Warp.env_meet] at hm <;> first
          | exact (apart lead hm).elim
          | (subst hm; exact .inl (.free (by omega) live pc addr rfl name ev))
          | (subst hm; exact .inr ⟨t,k,_,_,_,rfl,ev,.inr ⟨a,rfl,live.le,pc,addr⟩⟩)
  | multiply pc =>
    exfalso
    obtain ⟨_,_,us,rfl,_,all⟩ := Lachesis.Project.Words.multiply run
    rcases hit with ⟨hs,ha,_,_⟩|⟨hu,ha,m,_⟩
    · obtain rfl := List.mem_singleton.mp hs
      obtain ⟨_,_,eq⟩ := List.mem_map.mp ha
      cases eq
    exact absurd (all _ hu _ ha _ m) (by simp [windowLoc])
  | load pc len => exact (load_alone hit run).elim

include F in
/-- In a complete execution the changes are three steps from the base 0. -/
theorem stepped {home : Nat} (at_ : G.In e (.alloc home)) (mem : G.IsMemOp e) (init : ¬G.IsInit e) :
    ∃ u : Fin ℓ.nctas, u.val = home ∧ ((∃ n, Step3 v u n e) ∨ Peek G u e) := by
  rcases changed v at_ mem init with (⟨lane,live,pc,even,⟨y,first,fit⟩,at',pos,ev⟩|⟨lane,live,pc,rfl,pos,ev⟩|⟨lane,live,pc,addr,rfl,pos,ev⟩)|
    ⟨t,k,st,c,y,rfl,ev,which⟩
  · obtain rfl := base_zero v (Full.whole F) pc fit first
    rename_i t _ _ _
    have diff := mate_ne h t.1.isLt
    rcases at' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨t.1,rfl,.inl ⟨0,.take lane even (.inl rfl) live pc (by simp) pos ev⟩⟩
    refine ⟨⟨_,(mate_spec h t.1.isLt).1⟩,rfl,.inl ⟨0,.take lane even (.inr rfl) live pc ?_ pos ev⟩⟩
    rw [ite_eq_right fun eq => diff (congrArg Fin.val eq).symm]
  · exact ⟨_,rfl,.inl ⟨1,.quit rfl lane live pc pos ev⟩⟩
  · obtain rfl := Option.some.inj (addr.symm.trans ((F.zero _ _ live.le).1 (by omega) (by omega)))
    exact ⟨_,rfl,.inl ⟨2,.free rfl lane live pc pos ev⟩⟩
  refine ⟨⟨_,(mate_spec h t.1.isLt).1⟩,rfl,.inr ⟨_,_,_,_,_,ev,which.imp_right ?_⟩⟩
  rintro ⟨a,rfl,live,pc,addr⟩
  obtain rfl := Option.some.inj (addr.symm.trans ((F.zero t k live).1 (by omega) (by omega)))
  rfl

/-! ## Its three states -/

/-- The allocator's state before step `n`, and after the last. -/
def state : Nat → TmemState
  | 0 => .init
  | 1 => ⟨TmemState.init.sizes.set 0 16,16⟩
  | 2 => ⟨TmemState.init.sizes.set 0 16,0⟩
  | _ => ⟨TmemState.init.sizes,0⟩

def update : Nat → Upd | 0 => .alloc 0 16 | 1 => .relinquish | _ => .dealloc 0 16

theorem advances : ∀ n < 3, (update n).eval (.tmem (state n)) = some (.tmem (state (n+1))) := by decide

theorem released : (Val.tmem (state 3)).owed = false ∧ (Val.tmem (state 0)).owed = false := by decide

theorem Step3.form {u : Fin ℓ.nctas} {n : Nat} (s : Step3 v u n e) : n < 3 ∧ ∃ t r k bl y, G.ev e = .own t r k (.acc ⟨[.alloc u],.rmw .weak (update n) bl y⟩) := by
  cases s with
  | take _ _ _ _ _ _ _ ev => exact ⟨by decide,_,_,_,_,_,ev⟩
  | quit _ _ _ _ _ ev => exact ⟨by decide,_,_,_,_,_,ev⟩
  | free _ _ _ _ _ ev => exact ⟨by decide,_,_,_,_,_,ev⟩

variable {u : Fin ℓ.nctas} {n m : Nat}

/-- The taking lane leads the pair of the allocator's CTA. -/
theorem taker {t : Thread ℓ} (h : Host ℓ program a b c) (pair : u = t.1 ∨ u.val = mate ℓ t.1) : Paired ℓ u t.1 := by
  rcases pair with e|e
  · exact .inl e.symm
  exact .inr (by rw [e]; exact (mate_spec h t.1.isLt).2.2.1.symm)

include F in
theorem Step3.unique (a : Step3 v u n e) (b : Step3 v u n f) : e = f := by
  cases a with
  | @take t _ _ _ _ zero even pair live pc early name _ =>
    cases b with
    | @take t' _ _ _ _ zero' even' pair' live' pc' early' name' _ =>
      obtain rfl : t = t' := Prod.ext (leads_cta h (taker h pair) even (taker h pair') even') (Fin.ext (zero.trans zero'.symm))
      obtain rfl := (v.run t).once (F.real t) single (onward 813 (by decide)) live live' pc pc'
      obtain rfl := early.trans early'.symm
      exact v.index.inj (name.trans name'.symm)
  | @quit t _ _ _ cta zero live pc name _ =>
    cases b with
    | @quit t' _ _ _ cta' zero' live' pc' name' _ =>
      obtain rfl : t = t' := Prod.ext (cta.trans cta'.symm) (Fin.ext (zero.trans zero'.symm))
      obtain rfl := (v.run t).once (F.real t) quits_once (onward 1026 (by decide)) live live' pc pc'
      exact v.index.inj (name.trans name'.symm)
  | @free t _ _ _ cta zero live pc name _ =>
    cases b with
    | @free t' _ _ _ cta' zero' live' pc' name' _ =>
      obtain rfl : t = t' := Prod.ext (cta.trans cta'.symm) (Fin.ext (zero.trans zero'.symm))
      obtain rfl := (v.run t).once (F.real t) ending (onward 1080 (by decide)) live live' pc pc'
      exact v.index.inj (name.trans name'.symm)

/-- An event is a step of one number only. -/
theorem Step3.index (a : Step3 v u n e) (b : Step3 v u m e) : n = m := by
  obtain ⟨hn,_,_,_,_,_,he⟩ := a.form
  obtain ⟨hm,_,_,_,_,_,hf⟩ := b.form
  have eq := he.symm.trans hf
  have same : update n = update m := by injection eq with _ _ _ z; injection z with z; injection z with _ z; injection z
  have : ∀ n < 3, ∀ m < 3, update n = update m → n = m := by decide
  exact this n hn m hm same

include F in
/-- **The steps are ordered.** -/
theorem Step3.before (a : Step3 v u n e) (b : Step3 v u m f) (lt : n < m) : G.Cause e f := by
  have ne : e ≠ f := by rintro rfl; exact absurd (a.index b) (by omega)
  cases a with
  | take zero even pair live pc early _ ev =>
    have small : ∀ {x : Nat} {p : Prop} [Decidable p], x = (if p then 2 else 3) → x < 6 := by intro x p _ e; split at e <;> omega
    cases b with
    | take => omega
    | quit cta zero' live' pc' _ ev' | free cta zero' live' pc' _ ev' =>
      subst cta
      exact Exec.BaseCause.cause (joined v (Full.whole F) (Full.opened F) zero zero' even pair pc live ev (small early) ev' live' (by omega) (by omega)) ne (Exec.proxy_own ev) (Exec.proxy_own ev')
  | @quit t k _ _ cta zero live pc _ ev =>
    cases b with
    | take | quit => omega
    | @free t' k' _ _ cta' zero' live' pc' _ ev' =>
      obtain rfl : t = t' := Prod.ext (cta.trans cta'.symm) (Fin.ext (zero.trans zero'.symm))
      have lt' : k < k' := by
        by_contra! le
        have := (v.run t).past_head quits_once (k := k') (j := k) (by omega) le live.le
        omega
      exact (Exec.BaseCause.of_allocator (v.index.part.events.order ev ev' (.inl lt')) (by simp [Exec.allocator,Exec.tcgen05,Exec.acc?,ev])).cause ne
        (Exec.proxy_own ev) (Exec.proxy_own ev')
  | free =>
    obtain ⟨_,_⟩ := b.form
    omega

include F in
theorem quit_at {t : Thread ℓ} {k : Nat} (zero : t.2.val = 0) (live : k < (runs t).length) (pc : ((v.run t).st k).pc = 1026)
    (clean' : ((v.run t).st (k+1)).fault = false) : ∃ e, Step3 v t.1 1 e := by
  have row := List.getElem?_eq_getElem live
  have good := F.real t row
  rcases Grant.quits h (Flow.took (by rw [pc]; exact Defined.Mma.quits) rfl good.fault good) with ⟨_,bad⟩|⟨mt,x,blk,w,eq,_⟩
  · rw [clean'] at bad; cases bad
  obtain ⟨e,name,ev⟩ := emitted F.total row (st := 2) (n := 0) (by rw [eq]; simp [syncEvs,closing,zero,Grant.quit]; rfl)
  exact ⟨e,.quit rfl zero live pc name ev⟩

include F in
theorem free_at {t : Thread ℓ} {k : Nat} (zero : t.2.val = 0) (live : k < (runs t).length) (pc : ((v.run t).st k).pc = 1080)
    (clean' : ((v.run t).st (k+1)).fault = false) : ∃ e, Step3 v t.1 2 e := by
  have row := List.getElem?_eq_getElem live
  have good := F.real t row
  have addr : ((v.run t).st k).val (Prog.env (ℓ.prog program) t) (.reg 683) = some 0 := (F.zero t k live.le).1 (by omega) (by omega)
  have cols : ((v.run t).st k).val (Prog.env (ℓ.prog program) t) (.reg 904) = some 512 :=
    (v.run t).calculate (xs := [512]) (v.start t) rfl live.le Defined.Mma.kept Defined.Mma.size (by omega) pc.le (fun _ _ _ => rfl)
  rcases Grant.freed h addr cols (Flow.took (by rw [pc]; exact Defined.Mma.frees) rfl good.fault good) with ⟨_,bad⟩|⟨mt,x,y,blk,w,eq,_⟩
  · rw [clean'] at bad; cases bad
  obtain ⟨e,name,ev⟩ := emitted F.total row (st := 2) (n := 0) (by rw [eq]; simp [syncEvs,closing,zero,Grant.free]; rfl)
  exact ⟨e,.free rfl zero live pc name ev⟩

include F in
theorem take_for {t : Thread ℓ} {k : Nat} (zero : t.2.val = 0) (live : k < (runs t).length) (lo : 813 < ((v.run t).st k).pc)
    (hi : ((v.run t).st k).pc ≤ 1081) : ∃ e, Step3 v t.1 0 e := by
  obtain ⟨t',k',zero',even,pair,pc,go,live',_⟩ := granter v (Full.whole F) (Full.opened F) zero live lo hi
  have row := List.getElem?_eq_getElem live'
  have good := F.real t' row
  rcases clean v (Full.whole F) row (run_grant v row pc good) pc with ⟨_,bad⟩|⟨mt,mid,w,given,eq,_⟩
  · rw [bad] at go; change ((v.run t').st k').pc = 814 at go; omega
  rw [zero',ite_eq_left (by rfl)] at given
  have diff := mate_ne h t'.1.isLt
  cases given with
  | @even _ p₁ p₂ p₃ _ more tail =>
    rcases pair with same|other
    · obtain ⟨e,name,ev⟩ := emitted F.total row (st := 2) (n := 0) (by rw [eq]; rfl)
      exact ⟨e,.take zero' even (.inl same) live' pc (by rw [ite_eq_left same]) name (by rw [same]; exact ev)⟩
    obtain ⟨e,name,ev⟩ := emitted F.total row (st := 3) (n := 0) (by rw [eq]; rfl)
    refine ⟨e,.take zero' even (.inr other) live' pc ?_ name (by rw [other]; exact ev)⟩
    rw [ite_eq_right]
    intro same
    exact diff ((congrArg Fin.val same).symm.trans other)
  | odd odd => omega

include F in
/-- **Each step has had the ones before it.** -/
theorem Step3.prior (b : Step3 v u m f) (lt : n < m) : ∃ e, Step3 v u n e := by
  cases b with
  | take => omega
  | quit cta zero live pc _ _ =>
    subst cta
    obtain rfl : n = 0 := by omega
    exact take_for F zero live (by omega) (by omega)
  | free cta zero live pc _ _ =>
    subst cta
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
    · exact take_for F zero live (by omega) (by omega)
    obtain ⟨j,before,at_⟩ := earlier F (follows (v := v) _) quits_first (by decide) live pc
    exact quit_at F zero (before.trans live) at_ ((F.real _).clean _ (by omega))

theorem Step3.facts (a : Step3 v u n e) : G.Reads e ∧ G.Writes e ∧ ¬G.IsInit e ∧ ¬G.IsNc e ∧ G.In e (.alloc u) := by
  obtain ⟨_,_,_,_,_,_,ev⟩ := a.form
  refine ⟨?_,?_,by simp [Exec.IsInit,ev],by simp [Exec.IsNc,ev],by rw [Exec.In,Exec.fp,ev]; exact List.mem_singleton.2 rfl⟩
  · rw [Exec.Reads,Exec.acc?,ev]; rfl
  rw [Exec.Writes,Exec.acc?,ev]; rfl

theorem Peek.pure {home : Nat} (p : Peek G home e) : ¬G.Writes e := by
  obtain ⟨_,_,_,_,_,ev,_⟩ := p
  simp [Exec.Writes,Exec.acc?,ev,Op.writes,Op.mapR]

theorem start_state (v : View h runs G) {home : Nat} {w : E} (init : G.IsInit w) (at_ : G.In w (.alloc home)) : G.wv w = .tmem (state 0) := by
  obtain ⟨l,z,hw⟩ := init
  obtain rfl : l = .alloc home := by simpa [Exec.In,Exec.fp,hw,eq_comm] using at_
  obtain ⟨y,hy⟩ := v.index.part.initial (.alloc home)
  obtain rfl := v.index.part.events.init_unique hw hy
  rw [Exec.wv,hw]
  exact (Event.init.inj (hw.symm.trans hy)).2

include F in
/-- An event at an allocator reaches nothing else. -/
theorem lone {home : Nat} {l : Loc} (at_ : G.In e (.alloc home)) (here : G.In e l) : l = .alloc home := by
  by_cases init : G.IsInit e
  · obtain ⟨l',z,hw⟩ := init
    simp only [Exec.In,Exec.fp,hw,List.mem_singleton] at at_ here
    rw [here,at_]
  by_cases mem : G.IsMemOp e
  · obtain ⟨u,rfl,⟨n,s⟩|p⟩ := stepped F at_ mem init
    · obtain ⟨_,_,_,_,_,_,ev⟩ := s.form
      rw [Exec.In,Exec.fp,ev] at here; exact List.mem_singleton.mp here
    obtain ⟨_,_,_,_,_,ev,_⟩ := p
    rw [Exec.In,Exec.fp,ev] at here; exact List.mem_singleton.mp here
  cases ev : G.ev e with
  | init l v => exact (init ⟨l,v,ev⟩).elim
  | unit g a => exact (mem (by cases a with | mk fp op => cases op <;> simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,ev,Op.reads,Op.writes])).elim
  | own t r k x =>
    cases x with
    | meet m o i => simp only [Exec.In,Exec.fp,ev,Ev.fp,List.mem_singleton] at at_ here; rw [here,at_]
    | acc a => exact (mem (by cases a with | mk fp op => cases op <;> simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,ev,Op.reads,Op.writes,Op.mapR])).elim
    | _ => simp [Exec.In,Exec.fp,ev,Ev.fp] at at_

include F in
/-- **The state a step reads is the one the steps before it left.** -/
theorem Step3.states : ∀ {n e}, Step3 v u n e → G.rv e = .tmem (state n) ∧ G.wv e = .tmem (state (n+1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e s
  obtain ⟨rd,wr,init,nc,at_⟩ := s.facts
  obtain ⟨w,rf⟩ := v.admitted.wf.rf_total e _ rd at_
  obtain ⟨ww,_,atW,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  have small := s.form.1
  have value : G.wv w = .tmem (state n) := by
    by_cases iw : G.IsInit w
    · rcases Nat.eq_zero_or_pos n with rfl|pos
      · exact start_state v iw atW
      obtain ⟨y,sy⟩ := s.prior F pos
      obtain ⟨_,wy,iy,_,atY⟩ := sy.facts
      have c := sy.before F s pos
      exact (v.admitted.no_read_init rf nc iw wy atY iy (by rintro rfl; exact absurd (sy.index s) (by omega)) c).elim
    obtain ⟨u',eq,⟨m,sw⟩|p⟩ := stepped F atW (.inr ww) iw
    swap; · exact (p.pure ww).elim
    obtain rfl := Fin.ext eq
    rcases Nat.lt_trichotomy m n with lt|rfl|gt
    · by_cases next : m+1 = n
      · subst next; exact (ih m lt sw).2
      obtain ⟨y,sy⟩ := s.prior F (show m+1 < n by omega)
      obtain ⟨_,wy,iy,_,atY⟩ := sy.facts
      have ne₁ : y ≠ w := by rintro rfl; exact absurd (sy.index sw) (by omega)
      have ne₂ : y ≠ e := by rintro rfl; exact absurd (sy.index s) (by omega)
      exact (v.admitted.no_read_overwritten rf nc wy atY ne₁ ne₂ (sy.before F s (by omega))
        (v.admitted.co_of_cause ww wy ⟨_,atW,atY⟩ ne₁.symm (sw.before F sy (by omega)))).elim
    · obtain rfl := sw.unique F s
      exact (v.admitted.rf_self rf iw).elim
    exact (v.admitted.not_cause_rf rf nc (s.before F sw gt)).elim
  have read : G.rv e = .tmem (state n) := by
    rw [← value]
    exact v.admitted.rv_one (fun e l' a b => lone F a b) rf (by rw [value]; rfl)
  refine ⟨read,?_⟩
  obtain ⟨_,_,_,_,_,y,ev⟩ := s.form
  have same : y = .tmem (state n) := by rw [← read]; simp [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]
  have go := advances n small
  simp [Exec.wv,Exec.acc?,ev,Op.mapR,same,go]

include F in
/-- A lane of the MMA warp that has exited has freed. -/
theorem freed_by {t : Thread ℓ} (warp : t.2.val/32 = 0) (done : Exited (Prog.env (ℓ.prog program) t) ((v.run t).st (runs t).length)) :
    ∃ k, k+1 < (runs t).length ∧ ((v.run t).st k).pc = 1080 := by
  obtain ⟨p,s⟩ := (v.log t).chose
  have entered := s.active done
  have high : program.body.length ≤ ((v.run t).st (runs t).length).pc := List.getElem?_eq_none_iff.mp done
  have size : 1853 < program.body.length := by decide +kernel
  have role := multiplier warp
  unfold View.assigned at role
  obtain ⟨j,band,_⟩ := s.body
  rw [role] at band
  have small : j ≤ (runs t).length := by
    by_contra! late
    have := (band.inside entered late le_rfl).2
    change _ < 1081 at this
    omega
  have pc : ((v.run t).st j).pc = 1081 := band.endAt small
  have lt : j < (runs t).length := by
    rcases small.eq_or_lt with eq|lt
    · rw [← eq] at high; omega
    exact lt
  obtain ⟨k,before,at_⟩ := earlier F (follows (v := v) t) frees_last (by decide) lt pc
  exact ⟨k,by omega,at_⟩

include F in
/-- **An allocator ends empty**, once its CTA's performing lane has exited. -/
theorem emptied {home : Nat} {w : E} (wr : G.Writes w) (at_ : G.In w (.alloc home))
    (done : ∀ t : Thread ℓ, t.1.val = home → t.2.val = 0 → (∃ t' : Thread ℓ, runs t' ≠ [] ∧ ℓ.clusters.clu t'.1 = ℓ.clusters.clu t.1) →
      Exited (Prog.env (ℓ.prog program) t) ((v.run t).st (runs t).length)) (owed : (G.wv w).owed = true) : ∃ w', G.co w w' := by
  by_cases init : G.IsInit w
  · rw [start_state v init at_,released.2] at owed; cases owed
  obtain ⟨u,rfl,⟨n,s⟩|p⟩ := stepped F at_ (.inr wr) init
  swap; · exact (p.pure wr).elim
  have small := s.form.1
  rcases (show n = 2 ∨ n < 2 by omega) with rfl|lt
  · rw [s.states F |>.2,released.1] at owed; cases owed
  have some_ {t : Thread ℓ} {k : Nat} (lt : k < (runs t).length) : runs t ≠ [] := by intro e; rw [e] at lt; cases lt
  have ran : ∃ t' : Thread ℓ, runs t' ≠ [] ∧ ℓ.clusters.clu t'.1 = ℓ.clusters.clu u := by
    cases s with
    | @take t k _ _ _ _ _ pair live =>
      exact ⟨t,some_ live,together h (taker h pair)⟩
    | @quit t k _ _ cta _ live | @free t k _ _ cta _ live => exact ⟨t,some_ live,by rw [cta]⟩
  obtain ⟨k,live,pc⟩ := freed_by F (t := allocator h u) (by simp [allocator]) (done (allocator h u) rfl rfl ran)
  obtain ⟨f,free⟩ := free_at F (t := allocator h u) rfl (by omega) pc ((F.real _).clean _ live)
  obtain ⟨_,wf,_,_,atF⟩ := free.facts
  refine ⟨f,v.admitted.co_of_cause wr wf ⟨_,at_,atF⟩ ?_ (s.before F free lt)⟩
  rintro rfl
  exact absurd (s.index free) (by omega)

include F in
/-- A wait at an allocator, or a step, is defined on what it reads. -/
theorem allocator_defined {home : Nat} {a : Σ p, Op E p} (at_ : G.In e (.alloc home)) (act : a ∈ G.acc? e) : a.2.defined = true := by
  have init : ¬G.IsInit e := by rintro ⟨_,_,ev⟩; simp [Exec.acc?,ev] at act
  have mem : G.IsMemOp e := by
    obtain ⟨p,op⟩ := a
    rw [Exec.IsMemOp,Exec.Reads,Exec.Writes,Option.mem_def.mp act]
    cases op <;> simp [Op.reads,Op.writes] <;> split <;> trivial
  obtain ⟨u,rfl,⟨n,s⟩|p⟩ := stepped F at_ mem init
  · obtain ⟨small,_,_,_,_,y,ev⟩ := s.form
    have read := (s.states F).1
    have same : y = .tmem (state n) := by rw [← read]; simp [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]
    simp only [Exec.acc?,ev,Option.mem_def,Option.some.injEq] at act
    subst act
    simp [Op.defined,Op.mapR,same,advances n small]
  obtain ⟨t,r,k,c',y,ev,kind⟩ := p
  have rd : G.Reads e := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  obtain ⟨w,rf⟩ := v.admitted.wf.rf_total e _ rd at_
  obtain ⟨ww,_,atW,_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  obtain ⟨m,hm,value⟩ : ∃ m ≤ 3, G.wv w = .tmem (state m) := by
    by_cases iw : G.IsInit w
    · exact ⟨0,by decide,start_state v iw atW⟩
    obtain ⟨u',eq,⟨m,sw⟩|p⟩ := stepped F atW (.inr ww) iw
    · obtain rfl := Fin.ext eq
      exact ⟨m+1,sw.form.1,(sw.states F).2⟩
    exact (p.pure ww).elim
  have read := v.admitted.rv_one (fun e l' a b => lone F a b) rf (by rw [value]; rfl)
  have same : y = .tmem (state m) := by rw [← value,← read]; simp [Exec.rv,Exec.acc?,ev,Op.mapR,Op.rv?]
  simp only [Exec.acc?,ev,Option.mem_def,Option.some.injEq] at act
  subst act
  rcases kind with rfl|rfl <;> simp [Op.defined,Op.mapR,same,Cond.eval]

end Lachesis.Gemm.Cells
