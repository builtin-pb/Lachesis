import Kernels.Cast.Pipeline.Act
import Proofs.Kit.Facts

/-! # A line's step is its act -/

namespace Lachesis.Pipeline
open Flow

variable {L : Type} {e : Env Nat L} {ρ : Valuation} {b : Regs} {s s' : State} {r : StepOut L}
  {reduce : Term → Term} {i : Instr Nat} {a : Act Term} {vs : List (Nat × Value)} {p : Nat}

@[simp] theorem val_imm (n : Nat) : s.val e (.imm n) = some n := rfl

@[simp] theorem val_reg (d : Nat) : s.val e (.reg d) = s.regs d := rfl

private theorem word : (2 : Nat)^32 = 4294967296 := rfl

private theorem named_ok {d n : Nat} (named : ∀ d v, reply i = some d → s'.regs d = some v → ρ p = v)
    (hr : reply i = some d) (hv : s'.regs d = some n) : Fits ρ (some (.var p)) n :=
  fits_term.mpr (named d n hr hv)

/-- A bulk copy out of shared memory in the thread's open group: its issue and one unit, the read and its copy. -/
theorem step_drain {dst src k : Src Nat} {nd ns nk : Nat} (hd : s.val e dst = some nd) (hs : s.val e src = some ns)
    (hk : s.val e k = some nk) {told : Told} {pick : Pick}
    (h : Instr.step e s told pick (.cpBulk (.sp .global) (.sp .shared) dst src (.bytes k) none none false) = some (r,s')) :
    ∃ ls ld v, e.bytes (.sp .shared) 16 (nk % 2^32) ns = some ls ∧ e.bytes (.sp .global) 16 (nk % 2^32) nd = some ld ∧
      r = storeRec ls ld v ∧ s' = s.adv := by
  obtain ⟨b, ps, ls, ld, lf, sg, hd', ha, hb, hps, hls, hld, hlf, hsg, rfl, rfl⟩ := bulk_one h (.inl ⟨k, rfl⟩)
  cases hb
  cases hsg
  rw [TState.num_of_val hd, TState.num_of_val hs] at hps
  simp only [Env.copies, hk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.guard_eq_some'] at hps
  obtain ⟨_, rfl, _, ⟨_, h₁, h₂⟩, rfl⟩ := hps
  simp [copies_some, copies_none, Function.comp_def] at hls hld hlf
  subst hlf
  exact ⟨ls, ld, told.unit 0 1, by simp [Env.bytes, h₁, hls], by simp [Env.bytes, h₂, hld], by simp [storeRec], rfl⟩

theorem emit_took (hw : e.window = 0) (hs : Sound ρ reduce) (h : Models ρ b s) (he : emit reduce p b i = some (a,vs))
    (ht : Took e s i r s') (hf : r.fails = false)
    (named : ∀ d v, reply i = some d → s'.regs d = some v → ρ p = v) :
    (a.map (Term.eval ρ)).Record e s (ρ p) r ∧ s'.pc = next e.code.length s.pc i ∧ Models ρ (leave b vs) s' := by
  obtain ⟨told,pick,hc⟩ := ht
  revert he
  fun_cases emit reduce p b i <;> intro he
  all_goals try contradiction
  all_goals simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at he
  case case1 o d xs =>
    obtain ⟨_,-,he⟩ := he
    split at he
    · rename_i det
      obtain ⟨ws,hx,he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      rw [← hw] at hx
      obtain ⟨ns,hn,hv⟩ := h.reads hs hx
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,hn,
        Option.guard_eq_some',exists_eq_left'] at hc
      obtain ⟨_,⟨-,given⟩,rfl,rfl⟩ := hc
      exact ⟨rfl,rfl,(h.set (calc_fits hs hv given) d).adv⟩
    · rename_i det
      obtain ⟨_,-,ts,hx,he⟩ : ∃ _ : Unit, _ ∧ ∃ ts, xs.mapM (arg reduce b) = some ts ∧ some (Act.alu o ts, [(d, some (Term.var p))]) = some (a,vs) := by
        simpa only [Option.bind_eq_some_iff] using he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
        args_ok hw hs h hx,Option.guard_eq_some',exists_eq_left'] at hc
      obtain ⟨_,⟨-,given⟩,rfl,rfl⟩ := hc
      have val := named_ok named (d := d) (by simp [reply,det]) (n := pick.num 0) (by simp [TState.set,TState.adv])
      rw [fits_term] at val
      exact ⟨⟨rfl,by rw [show ρ p = pick.num 0 from val]; exact given⟩,rfl,(h.set (fits_term.mpr val) d).adv⟩
  case case2 =>
    obtain ⟨rfl,rfl⟩ := he
    simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    exact ⟨rfl,rfl,h.change rfl⟩
  case case3 sp k d x =>
    obtain ⟨t,hx,rfl,rfl⟩ := he
    simp only [Instr.step,loadStep,Env.elems_one,arg_ok hw hs h hx,List.length_singleton,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
      Option.map_eq_some_iff] at hc
    obtain ⟨_,⟨fp,hb,rfl⟩,rfl,rfl⟩ := hc
    have val := named_ok named (d := d) rfl (n := (told.own 0).loaded k (pick.num 0)) (by simp [TState.set,TState.adv])
    exact ⟨⟨fp,told.own 0,hb,by rw [show ρ p = _ from fits_term.mp val]; exact Val.loads ..,rfl⟩,rfl,(h.set val d).adv⟩
  case case4 sp k x y =>
    obtain ⟨t,hx,u,hy,rfl,rfl⟩ := he
    simp only [Instr.step,Env.elems_one,arg_ok hw hs h hx,arg_ok hw hs h hy,List.length_singleton,List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
      Option.map_eq_some_iff] at hc
    obtain ⟨_,⟨fp,hb,rfl⟩,rfl,rfl⟩ := hc
    exact ⟨⟨fp,hb,rfl⟩,rfl,h.adv⟩
  case case5 o d x y =>
    obtain ⟨_,_,t,hx,u,hy,rfl,rfl⟩ := he
    simp only [Instr.step,arg_ok hw hs h hx,arg_ok hw hs h hy,List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
      Option.guard_eq_some'] at hc
    obtain ⟨fp,hb,_,-,rfl,rfl⟩ := hc
    have val := named_ok named (d := d) rfl (n := (told.own 0).loaded 4 (pick.num 0)) (by simp [TState.set,TState.adv])
    exact ⟨⟨fp,told.own 0,hb,rfl⟩,rfl,(h.set val d).adv⟩
  case case6 =>
    obtain ⟨rfl,rfl⟩ := he
    simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    exact ⟨rfl,rfl,h.adv⟩
  case case7 =>
    obtain ⟨rfl,rfl⟩ := he
    have hc : meetStep e s (.bar (.imm 0) (.imm 0) .sync) 0 false told pick
        (barEvs (e.bar 0) (0,none) 0 e.ctaSize (weight e) true (told.own 2) (told.own 3))
        (some s) (ArgOk 0 told.ins) = some (r,s') := by
      simpa [Instr.step,TState.barId,TState.val,Env.barCount] using hc
    obtain ⟨-,rfl,_,eq,rfl⟩ := meetStep_ok hc hf
    cases eq
    exact ⟨⟨told,_,_,rfl⟩,rfl,h.change rfl⟩
  case case8 d q x n m =>
    obtain ⟨_,hg,t,hx,rfl,rfl⟩ := he
    obtain ⟨rfl,ne⟩ := (Option.guard_eq_some' _).mp hg
    simp only [Instr.step,arg_ok hw hs h hx,val_imm,Option.bind_eq_bind,Option.bind_some] at hc
    obtain ⟨-,rfl,_,eq,rfl⟩ := meetStep_ok hc hf
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp eq
    have val := named_ok named (d := d) rfl (n := o.arg) (by simp [TState.set,TState.adv,ne])
    refine ⟨⟨told,by rw [List.append_nil]; rfl,o,ho,fits_term.mp val⟩,rfl,?_⟩
    exact ((h.set val d).set (fits_unknown _ _) q).change rfl
  case case9 x y =>
    obtain ⟨t,hx,u,hy,rfl,rfl⟩ := he
    simp only [Instr.step,arg_ok hw hs h hx,arg_ok hw hs h hy,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hc
    obtain ⟨fp,hb,k,hk,rfl,rfl⟩ := hc
    exact ⟨⟨fp,k,hb,hk,rfl⟩,rfl,h.adv⟩
  case case10 d x y =>
    obtain ⟨t,hx,u,hy,rfl,rfl⟩ := he
    simp only [Instr.step,arg_ok hw hs h hx,arg_ok hw hs h hy,val_imm,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hc
    obtain ⟨fp,hb,k,hk,rfl,rfl⟩ := hc
    have : k.1 = 1 := by
      have := (Option.dite_none_right_eq_some.mp hk).2
      rw [← Option.some.inj this]; rfl
    exact ⟨⟨fp,told.own 0,hb,by rw [this]⟩,rfl,(h.set (fits_unknown _ _) d).adv⟩
  case case11 d x q u d' v u' v' =>
    obtain ⟨_,hg,t,hx,rfl,rfl⟩ := he
    obtain ⟨rfl,rfl,rfl,hq⟩ := (Option.guard_eq_some' _).mp hg
    simp only [Instr.step,arg_ok hw hs h hx,arg_ok hw hs h hq,iter,runBody,Option.mapM_none,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hc
    obtain ⟨fp,hb,s1,⟨_,-,_,-,_,-,_,-,rfl⟩,_,-,rfl,rfl⟩ := hc
    refine ⟨⟨fp,told.own 0,told.own 1,hb,rfl⟩,rfl,?_⟩
    exact (((h.set (fits_unknown _ _) _).set (fits_unknown _ _) _).set (fits_unknown _ _) _).change rfl
  case case12 x =>
    obtain ⟨t,hx,rfl,rfl⟩ := he
    simp only [Instr.step,arg_ok hw hs h hx,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hc
    obtain ⟨fp,hb,rfl,rfl⟩ := hc
    exact ⟨⟨fp,told.own 0,hb,rfl⟩,rfl,h.adv⟩
  case case13 dst src n mb =>
    obtain ⟨t,ht,u,hu,m,hm,k,hk,rfl,rfl⟩ := he
    obtain ⟨ls,ld,lm,v,w,hls,hld,hlm,rfl,rfl⟩ := step_cpBulk hc
    rw [TState.num_of_val (arg_ok hw hs h ht)] at hld
    rw [TState.num_of_val (arg_ok hw hs h hu)] at hls
    rw [TState.num_of_val (arg_ok hw hs h hk)] at hlm
    rw [TState.num_of_val (arg_ok hw hs h hm)] at hls hld ⊢
    exact ⟨⟨ls,ld,lm,v,w,hls,hld,hlm,rfl⟩,rfl,h.adv⟩
  case case14 dst src n =>
    obtain ⟨t,ht,u,hu,m,hm,rfl,rfl⟩ := he
    obtain ⟨ls,ld,v,hls,hld,rfl,rfl⟩ := step_drain (arg_ok hw hs h ht) (arg_ok hw hs h hu) (arg_ok hw hs h hm) hc
    exact ⟨⟨ls,ld,v,hls,hld,rfl⟩,rfl,h.adv⟩
  all_goals
    obtain ⟨rfl,rfl⟩ := he
    simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    exact ⟨rfl,rfl,h.change rfl⟩

theorem emit_mask (he : emit reduce p b i = some (a,vs)) : i.mask.isSome = a.meets := by
  revert he
  fun_cases emit reduce p b i <;> intro he
  all_goals try contradiction
  all_goals simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at he
  case case1 =>
    obtain ⟨_,-,he⟩ := he
    split at he
    · obtain ⟨_,-,he⟩ := Option.bind_eq_some_iff.mp he
      cases he; rfl
    · obtain ⟨_,-,_,-,he⟩ : ∃ _ : Unit, _ ∧ ∃ ts, _ ∧ some (Act.alu _ ts, _) = some (a,vs) := by
        simpa only [Option.bind_eq_some_iff] using he
      cases he; rfl
  case case3 | case9 | case12 | case4 | case5 | case10 | case13 | case14 | case8 | case11 =>
    repeat first | (obtain ⟨rfl,-⟩ := he; exact rfl) | obtain ⟨_,_,he⟩ := he
  all_goals obtain ⟨rfl,-⟩ := he; rfl

private theorem can_of {i : Instr Nat} (pick : Pick) (h : (Instr.step e s .all pick i).isSome) : Can e s i := by
  obtain ⟨⟨r,z⟩,hz⟩ := Option.isSome_iff_exists.mp h
  exact ⟨.all,pick,r,z,hz⟩

/-- A legal act has a step. -/
theorem emit_can (hw : e.window = 0) (hs : Sound ρ reduce) (h : Models ρ b s) (he : emit reduce p b i = some (a,vs))
    (ok : (a.map (Term.eval ρ)).Legal e) : Can e s i := by
  revert he
  fun_cases emit reduce p b i <;> intro he
  all_goals try contradiction
  all_goals simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at he
  case case1 o d xs =>
    obtain ⟨_,hl,he⟩ := he
    have hl := (Option.guard_eq_some' _).mp hl
    split at he
    · rename_i det
      obtain ⟨ws,hx,he⟩ := Option.bind_eq_some_iff.mp he
      rw [← hw] at hx
      obtain ⟨ns,hn,hv⟩ := h.reads hs hx
      exact can_of (.all (o.apply ns)) (by simp [Instr.step,hn,AluOp.gives,detOp_unspec det,hl])
    · obtain ⟨_,hb,ts,hx,he⟩ : ∃ u : Unit, guard (o.supports AluOp.bounded = true) = some u ∧ ∃ ts, xs.mapM (arg reduce b) = some ts ∧ some (Act.alu o ts, [(d, some (Term.var p))]) = some (a,vs) := by
        simpa only [Option.bind_eq_some_iff] using he
      obtain ⟨n,hn⟩ := o.exists_result ((Option.guard_eq_some' _).mp hb) (ts.map (Term.eval ρ))
      exact can_of (.all n) (by simp [Instr.step,args_ok hw hs h hx,hn,hl])
  case case3 sp k d x =>
    obtain ⟨t,hx,rfl,rfl⟩ := he
    obtain ⟨fp,hb⟩ := Option.isSome_iff_exists.mp ok
    exact can_of .all (by simp [Instr.step,loadStep,Env.elems_one,arg_ok hw hs h hx,hb])
  case case4 sp k x y =>
    obtain ⟨t,hx,u,hy,rfl,rfl⟩ := he
    obtain ⟨fp,hb⟩ := Option.isSome_iff_exists.mp ok
    exact can_of .all (by simp [Instr.step,Env.elems_one,arg_ok hw hs h hx,arg_ok hw hs h hy,hb])
  case case5 o d x y =>
    obtain ⟨_,two,t,hx,u,hy,rfl,rfl⟩ := he
    have two := (Option.guard_eq_some' _).mp two
    obtain ⟨fp,hb⟩ := Option.isSome_iff_exists.mp ok
    exact can_of .all (by simp [Instr.step,arg_ok hw hs h hx,arg_ok hw hs h hy,hb,AtomOp.arity,two])
  case case7 =>
    exact can_of .all
      (by simp [Instr.step,TState.barId,TState.val,Env.barCount,meetStep,Instr.mask,full,show Nat.testBit 4294967295 e.lane = true from full_names _])
  case case8 d q x n m =>
    obtain ⟨_,hg,t,hx,rfl,rfl⟩ := he
    obtain ⟨rfl,ne⟩ := (Option.guard_eq_some' _).mp hg
    exact can_of .all
      (by simp [Instr.step,arg_ok hw hs h hx,meetStep,Instr.mask,full,show Nat.testBit 4294967295 e.lane = true from full_names _])
  case case9 x y =>
    obtain ⟨t,hx,u,hy,rfl,rfl⟩ := he
    obtain ⟨hb,hk⟩ := ok
    obtain ⟨fp,hb⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp hk
    rw [word] at hk
    exact can_of .all (by simp [Instr.step,arg_ok hw hs h hx,arg_ok hw hs h hy,hb,hk])
  case case10 d x y =>
    obtain ⟨t,hx,u,hy,rfl,rfl⟩ := he
    obtain ⟨fp,hb⟩ := Option.isSome_iff_exists.mp ok
    exact can_of .all (by simp [Instr.step,arg_ok hw hs h hx,arg_ok hw hs h hy,hb,mbCount])
  case case11 d x q u d' v u' v' =>
    obtain ⟨_,hg,t,hx,rfl,rfl⟩ := he
    obtain ⟨rfl,rfl,rfl,hq⟩ := (Option.guard_eq_some' _).mp hg
    obtain ⟨fp,hb⟩ := Option.isSome_iff_exists.mp ok
    exact can_of .all (by simp [Instr.step,arg_ok hw hs h hx,arg_ok hw hs h hq,hb,iter,runBody,TState.set,
      Exits,Guard.eval,AluOp.arity,AluOp.unspec,AluOp.lanes,AluOp.apply,Cmp.on,Cmp.test,toInt])
  case case12 x =>
    obtain ⟨t,hx,rfl,rfl⟩ := he
    obtain ⟨fp,hb⟩ := Option.isSome_iff_exists.mp ok
    exact can_of .all (by simp [Instr.step,arg_ok hw hs h hx,hb])
  case case13 dst src n mb =>
    obtain ⟨t,ht,u,hu,m,hm,k,hk,rfl,rfl⟩ := he
    obtain ⟨hn,h1,h2,h3⟩ := ok
    obtain ⟨ls,hls⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨ld,hld⟩ := Option.isSome_iff_exists.mp h2
    obtain ⟨lm,hlm⟩ := Option.isSome_iff_exists.mp h3
    refine ⟨.all,.all,_,_,step_cpBulk_some (ls := ls) (ld := ld) (lm := lm) _ _ ?_ (by simp) ?_ ?_ ?_ ?_⟩
    all_goals try simp only [TState.num_of_val (arg_ok hw hs h ht),TState.num_of_val (arg_ok hw hs h hu),
      TState.num_of_val (arg_ok hw hs h hm),TState.num_of_val (arg_ok hw hs h hk)]
    all_goals first | assumption | simp [arg_ok hw hs h ht,arg_ok hw hs h hu,arg_ok hw hs h hm,arg_ok hw hs h hk]
  case case14 dst src n =>
    obtain ⟨t,ht,u,hu,m,hm,rfl,rfl⟩ := he
    obtain ⟨hn,h1,h2⟩ := ok
    obtain ⟨ls,h1⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨ld,h2⟩ := Option.isSome_iff_exists.mp h2
    simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h1 h2
    obtain ⟨_,g1,h1⟩ := h1
    obtain ⟨_,g2,h2⟩ := h2
    rw [word] at h1 h2
    have hn : m.eval ρ % 16 = 0 := by rw [← Nat.mod_mod_of_dvd _ (show 16 ∣ 2^32 by norm_num)]; exact hn
    exact can_of .all (by
      simp [Instr.step,Env.dests,Env.copies,copies_some,copies_none,Function.comp_def,
        List.partition_eq_filter_filter,arg_ok hw hs h ht,arg_ok hw hs h hu,arg_ok hw hs h hm,hn,g1,g2,h1,h2])
  all_goals exact ⟨.all,.all,_,_,rfl⟩

end Lachesis.Pipeline
