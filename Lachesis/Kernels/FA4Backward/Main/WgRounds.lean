import Kernels.FA4Backward.Main.Prologue
import Kernels.FA4Backward.Private
import Proofs.Kit.RegisterRound
import Proofs.Kit.Warp.Protect
import Proofs.Kit.Realizable.Front.LayoutLookup

/-! # Warpgroup words in the main grid

Adapt GatedDelta.WordsPool and FA4Causal.Alloc to the five-launch program.
For uniqueness, use the script's meeting index and the actual event
name. In a stalled prefix the third stage might be absent, and the
word might still be held. Only the last obligation of Protected needs
full participation.
-/

namespace Lachesis.Backward.Main.Wg
open Front Setup Script Warp Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
    {c g i j k m pc : Nat} {r : Record} {e : H.E}
    {f : S.Thread → List Act} {finish : S.Thread → List Record → Prop}

abbrev word (c g : Nat) : Place := (some 1,.wg c g)

/-- The offer identifies the record. Its third stage has exactly
one access, whose bit is the local thread number modulo 128. -/
def Site (H : History S) (t : S.Thread) (i m : Nat) : Prop :=
  ∃ r ins v, (H.runs t)[i]? = some r ∧
    MeetR r ((S.prog.env t).meet full m) ⟨regPC (tid t/128),0⟩ ins ∧
    r.own[2]? = some [.acc ⟨[(some t.1.val,.wg (block t) (tid t/128))],
      .rmw .weak (.wg (regPC (tid t/128)) (tid t%128) (2^128-1)) none v⟩]

theorem Site.unique (a : Site H t i m) (b : Site H t j m) : i = j := by
  obtain ⟨_,_,_,hr,hm,_⟩ := a
  obtain ⟨_,_,_,hs,hn,_⟩ := b
  rw [shuffle_slot] at hm hn
  rcases lt_trichotomy i j with h|h|h
  · exact (Nat.lt_irrefl _ (Slots.order hr hm hs hn h)).elim
  · exact h
  exact (Nat.lt_irrefl _ (Slots.order hs hn hr hm h)).elim

private theorem Site.same {a b : H.E} {y z : Ev Place} (s : Site H t i m)
    (ha : H.X.ev a = .own t (t,i) 2 y) (hb : H.X.ev b = .own t (t,i) 2 z) : a = b := by
  obtain ⟨_,_,_,hr,_,one⟩ := s
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have index {e : H.E} {x : Ev Place} (he : H.X.ev e = .own t (t,i) 2 x) :
      name e = .own t i 2 0 := by
    obtain ⟨n,j,eq,nm,atJ⟩ := Prog.own_name hn he
    have same : n = i := congrArg Prod.snd eq.symm
    subst n
    cases j with
    | zero => exact nm
    | succ j => simp [ownAt,hr,one] at atJ
  exact inj ((index ha).trans (index hb).symm)

theorem Site.event (s : Site H t i m) (hc : H.Covered t i) :
    ∃ a v, H.X.ev a = .own t (t,i) 2
      (.acc ⟨[(some t.1.val,.wg (block t) (tid t/128))],
        .rmw .weak (.wg (regPC (tid t/128)) (tid t%128) (2^128-1)) none v⟩) := by
  obtain ⟨_,_,v,hr,_,one⟩ := s
  obtain ⟨a,ha⟩ := hc (k:=2) (j:=0)
    (y:=.acc ⟨[(some t.1.val,.wg (block t) (tid t/128))],
      .rmw .weak (.wg (regPC (tid t/128)) (tid t%128) (2^128-1)) none v⟩)
    (by simp [ownAt,hr,one])
  exact ⟨a,v,ha⟩

/-- The completion side of the proof needs only membership in the
action list, without a count of the preceding silent instructions. -/
theorem finished (h : (schedule f finish t).Finished t (H.runs t) (f t))
    (hp : pc = regPC (tid t/128))
    (mem : together t pc false (regJoin t pc) ∈ f t) :
    ∃ i m, Site H t i m := by
  obtain ⟨_,pos,_,hs⟩ := h
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨r,_,hr,form⟩ := hs.seen _ _ hj
  let m := 0 + (((f t).take j).map (schedule f finish t).meetings).sum
  have sh : shape t (together t pc false (regJoin t pc)) m r := form.1.1
  have pass : r.fails = false := form.2 _ rfl
  obtain ⟨⟨u,rfl⟩,_⟩ := sh
  subst pc
  refine ⟨pos j,m,_,u.ins,u.own 2,hr,⟨0,0,sync_head⟩,?_⟩
  unfold sync at pass ⊢
  dsimp only at pass ⊢
  split at pass <;> rename_i eq
  · rw [ite_eq_left eq]; rfl
  cases pass

/-- The part of the script needed on a partial execution. No
completeness, coherence or definedness assumption occurs here. -/
def Events (D : Setup S) (H : History S) (slot : S.Thread → Nat) (c g : Nat) : Prop :=
  ∀ ⦃e⦄, ¬H.X.IsInit e → H.X.IsMemOp e → H.X.In e (word c g) →
    ∃ t : S.Thread, ∃ i v, Active D t ∧ block t = c ∧ tid t/128 = g ∧ Site H t i (slot t) ∧
      H.X.ev e = .own t (t,i) 2
        (.acc ⟨[word c g],.rmw .weak (.wg (regPC g) (tid t%128) (2^128-1)) none v⟩)

private theorem initial (D : Setup S) (hi : H.X.IsInit e) (hl : H.X.In e (word c g)) :
    H.X.wv e = .wg 0 0 := by
  have one : 1 < S.launches.length := by simp [D.ls]
  obtain ⟨l,v,he⟩ := hi
  simp only [In,fp,he,List.mem_singleton] at hl
  subst l
  simp only [wv,he,H.graph.initial_value he]
  exact Launches.init_word (S:=S) ⟨1,one⟩ (l:=.wg c g) nofun

theorem protect {slot : S.Thread → Nat} {done : Prop} (ev : Events D H slot c g)
    (complete : done → ∀ t, Active D t → block t = c → tid t/128 = g →
      ∃ i m, Site H t i m ∧ H.Covered t i) :
    H.X.Protected (word c g) done := by
  classical
  have mode {a : H.E} (hi : ¬H.X.IsInit a) (hm : H.X.IsMemOp a)
      (hl : H.X.In a (word c g)) :
      H.X.Reads a ∧ H.X.Writes a ∧ H.X.obj a = true ∧ H.X.fp a = [word c g] := by
    obtain ⟨_,_,_,_,_,_,_,he⟩ := ev hi hm hl
    simp [Exec.Reads,Writes,obj,fp,he,Ev.fp,acc?,Op.reads,Op.writes,Op.obj,
      Upd.obj,word,Launches.host]
  have set : Set.Finite {a | ¬H.X.IsInit a ∧ H.X.Writes a ∧ H.X.In a (word c g)} :=
    H.graph.finite_own (Q:=fun a => ¬H.X.IsInit a ∧ H.X.Writes a ∧ H.X.In a (word c g))
      fun _ ⟨hi,hw,hl⟩ => by
        obtain ⟨_,_,_,_,_,_,_,he⟩ := ev hi (.inr hw) hl
        exact ⟨_,_,_,_,he⟩
  have mem : ∀ a, a ∈ set.toFinset ↔ ¬H.X.IsInit a ∧ H.X.Writes a ∧ H.X.In a (word c g) :=
    fun a => by simp
  let bit (a : H.E) := match H.X.ev a with
    | .own _ _ _ (.acc ⟨_, .rmw _ (.wg _ b _) _ _⟩) => b
    | _ => 0
  have readBit {a : H.E} {t : S.Thread} {i c g v}
      (he : H.X.ev a = .own t (t,i) 2
        (.acc ⟨[word c g],.rmw .weak (.wg (regPC g) (tid t%128) (2^128-1)) none v⟩)) :
      bit a = tid t%128 := by simp only [bit,he]
  have mask : ∀ b, (2^128-1).testBit b = decide (b < 128) := fun b => Nat.testBit_two_pow_sub_one ..
  obtain ⟨defined,closed⟩ := register_round H.ok (l:=word c g) (A:=set.toFinset)
    (site:=regPC g) (mask:=2^128-1) (bit:=bit)
    (fun _ => initial D)
    (fun a hw hl => by
      by_cases hi : H.X.IsInit a
      · exact .inl hi
      exact .inr ((mem a).mpr ⟨hi,hw,hl⟩))
    (fun a ha => by
      obtain ⟨hi,hw,hl⟩ := (mem a).mp ha
      obtain ⟨t,i,v,_,_,_,_,he⟩ := ev hi (.inr hw) hl
      rw [readBit he]; exact ⟨t,_,_,v,he⟩)
    (fun a ha => by
      obtain ⟨hi,hw,hl⟩ := (mem a).mp ha
      obtain ⟨t,_,_,_,_,_,_,he⟩ := ev hi (.inr hw) hl
      rw [readBit he,mask,decide_eq_true_eq]; exact Nat.mod_lt _ (by decide))
    (fun a ha b hb eq => by
      obtain ⟨hi,hw,hl⟩ := (mem a).mp ha
      obtain ⟨hi',hw',hl'⟩ := (mem b).mp hb
      obtain ⟨t,i,_,ht,ct,gt,st,he⟩ := ev hi (.inr hw) hl
      obtain ⟨u,j,_,hu,cu,gu,su,hf⟩ := ev hi' (.inr hw') hl'
      rw [readBit he,readBit hf] at eq
      obtain rfl : u = t := Setup.thread_ext (hu.launch.trans ht.launch.symm)
        (cu.trans ct.symm) (by omega)
      obtain rfl : j = i := su.unique st
      exact st.same he hf)
  have resource : H.X.space (word c g) = .res := by
    have one : 1 < S.launches.length := by simp [D.ls]
    obtain ⟨_,_,_,_,_,_,_,sp,_⟩ := H.graph
    rw [sp]
    simp only [word,Launches.prog,Option.bind_some,List.getElem?_eq_getElem one]
    rfl
  refine .resource resource (fun hm hi hl => ⟨(mode hi hm hl).1,(mode hi hm hl).2.2.1⟩)
    (fun ha hb hi hj hl hk => .inr ⟨(mode hi ha hl).2.2.1,(mode hj hb hk).2.2.1,
      fun l => by rw [In,In,(mode hi ha hl).2.2.2,(mode hj hb hk).2.2.2]⟩)
    (fun {a} hi hl op hop => defined a ((mem a).mpr
      ⟨hi,(mode hi (acc_mem hop).2 hl).2.1,hl⟩) op hop)
    fun hd a hw hi hl last => ?_
  rw [closed (fun b hb => ?_) a ((mem a).mpr ⟨hi,hw,hl⟩) last]
  · rfl
  rw [mask,decide_eq_true_eq] at hb
  obtain ⟨t,_,_,ht,ct,gt,_⟩ := ev hi (.inr hw) hl
  obtain ⟨u,⟨hu,cu,gu,bu⟩,_⟩ := ht.wg_seat hb
  obtain ⟨i,m,site,hc⟩ := complete hd u hu (cu.trans ct) (gu.trans gt)
  obtain ⟨x,_,hx⟩ := site.event hc
  rw [hu.launch,cu.trans ct,gu.trans gt] at hx
  refine ⟨x,(mem x).mpr ⟨not_init_own hx,?_,?_⟩,(readBit hx).trans bu⟩
  · simp [Writes,hx,acc?,Op.writes]
  simp [In,fp,hx,Ev.fp,word,Launches.host]

/-! ## Excluding accesses outside the meeting

As in MegaMoeEightGpus.BarFoot, hide just this field from instructions that
do not use it. This works for paired instructions, including the
allocator and the asynchronous units. No operand facts are needed. -/

private theorem outside (D : Setup S) (t : S.Thread) :
    MegaMoeEightGpus.Within { S.prog.env t with wg := none } (· ≠ word c g) := by
  have pair : (S.prog.env t).pair =
      ((job t).ℓ.env (job t).d (block t) (tid t)).pair.map fun p =>
        ⟨fun (o,l) => if o = some t.1.val then (p.peer l).map fun x => (some t.1.val,x)
          else none, (some t.1.val,p.hand)⟩ := by
    obtain ⟨κ,b,i⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  constructor
  · intro w al n l hl
    have eq : (S.prog.env t).locate w al n =
        (((job t).ℓ.env (job t).d (block t) (tid t)).locate w al n).map
          (fun x => (some t.1.val,x)) := by
      obtain ⟨κ,b,i⟩ := t
      simp only [Launches.prog]
      split <;> rfl
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp (eq.symm.trans hl)
    intro hit
    obtain rfl : x = .wg c g := (Prod.mk.inj hit).2
    have data := Realizable.Layout.locate hx
    simp [Realizable.Layout.Data,Realizable.Cell,Realizable.Byte,Loc.ByteAt] at data
  · intro f hf
    have plain : (S.prog.env t).multi = [] := by
      rw [Launches.env_own t,Launches.own_plain (D.common t).2.2.2.2.1]
      unfold Launches.late
      split <;> rfl
    change f ∈ (S.prog.env t).multi at hf
    rw [plain] at hf
    cases hf
  · intro b
    obtain ⟨κ,x,i⟩ := t
    simp only [Launches.prog]
    split <;> intro h <;> cases (Prod.mk.inj h).2
  · intro m
    obtain ⟨κ,x,i⟩ := t
    simp only [Launches.prog]
    split <;> intro h <;> cases (Prod.mk.inj h).2
  · intro m n
    change (S.prog.env t).meet m n ≠ _
    rw [Slots.slot_eq]
    intro h; cases (Prod.mk.inj h).2
  · intro l hl
    have eq : (S.prog.env t).alloc =
        ((job t).ℓ.env (job t).d (block t) (tid t)).alloc.map
          (fun x => (some t.1.val,x)) := by
      obtain ⟨κ,b,i⟩ := t
      simp only [Launches.prog]
      split <;> rfl
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp (eq.symm.trans hl)
    obtain ⟨_,_,rfl⟩ := KLaunch.env_alloc hx
    intro h; cases (Prod.mk.inj h).2
  · intro l hl; cases hl
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp (pair.symm.trans hp)
    change (if (job t).d.paired then some (pairOf (job t).ℓ.clusters (block t)) else none) =
      some q at hq
    split at hq <;> cases hq
    intro h; cases (Prod.mk.inj h).2
  · intro p hp l l' h
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp (pair.symm.trans hp)
    change (if (job t).d.paired then some (pairOf (job t).ℓ.clusters (block t)) else none) =
      some q at hq
    split at hq <;> cases hq
    obtain ⟨o,x⟩ := l
    dsimp only at h
    split at h
    · obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
      cases x <;> try cases hl
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hl
      intro eq; cases (Prod.mk.inj eq).2
    cases h

private theorem hidden {i : Instr Reg} {s : TState Reg} {u : Told} {v : Pick}
    {a : Env Reg Place} (other : i ≠ .setmaxnreg) :
    Instr.step { a with wg := none } s u v i = Instr.step a s u v i := by
  have val : TState.val { a with wg := none } = TState.val a := by
    funext s x; cases x <;> rfl
  cases i
  case setmaxnreg => exact (other rfl).elim
  case waitLoop | spin | casSpin => simp only [Instr.step,iter,Cond.loop_congr val,val]; rfl
  all_goals rfl

private theorem located (h : Active D t) {p : Guard Reg}
    (line : (S.prog.env t).code[pc]? = some (p,.setmaxnreg)) :
    pc ∈ [133,1613,2879] := by
  rw [(D.dispatch t).1,D.main t h.launch,D.entries.2.1,backward.body,
    ite_eq_right (by rw [h.launch]; decide)] at line
  by_cases hs : pc < 3164
  · rw [List.getElem?_append_left (by simpa using hs),List.getElem?_map,
      List.getElem?_range hs,Option.map_some,Option.some.injEq] at line
    rw [← reg_sites.1]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hs,by rw [line]⟩
  rw [List.getElem?_append_right (by simp only [List.length_map,List.length_range]; omega),
    List.length_map,List.length_range] at line
  rcases hpc : pc-3164 with _|_|x <;> rw [hpc] at line <;> cases line

private theorem valid (h : Active D t) {s z : TState Reg}
    (hv : Valid (S.prog.env t) s r z) :
    MegaMoeEightGpus.AllIn (· ≠ word c g) r ∨
    ∃ u, s.pc ∈ [133,1613,2879] ∧
      r = ⟨syncEvs (S.prog.env t) s full 0 false u ++ regJoin t s.pc u,[]⟩ := by
  unfold Valid at hv
  split at hv
  case h_2 => cases hv
  rename_i guard i line
  obtain ⟨u,v,hv⟩ := hv
  by_cases hi : i = .setmaxnreg
  · subst i
    simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hv
    obtain ⟨b,_,hb⟩ := hv
    cases b with
    | false =>
      change some (⟨[],[]⟩,s.adv) = some (r,z) at hb
      cases hb
      exact .inl (by simp [MegaMoeEightGpus.AllIn])
    | true =>
      change Instr.step (S.prog.env t) s u v .setmaxnreg = _ at hb
      simp only [Instr.step,h.wg.1,h.wg.2.1,h.wg.2.2,Option.bind_eq_bind,Option.bind_some] at hb
      obtain ⟨_,hr,_⟩ := meetStep_read hb
      rw [maskAt_full (i:=.setmaxnreg) (by rfl)] at hr
      dsimp only at hr
      split at hr
      · exact .inr ⟨u,located h line,hr.symm⟩
      rw [← hr]
      exact .inl (by simp [StepOut.fail,MegaMoeEightGpus.AllIn,meetEv])
  apply Or.inl
  apply MegaMoeEightGpus.foot (s:=s) (z:=z) (outside D t)
  unfold Valid
  rw [show ({ S.prog.env t with wg := none } : Env Reg Place).code[s.pc]? = _ from line]
  refine ⟨u,v,?_⟩
  unfold step
  have same : guard.eval { S.prog.env t with wg := none } s =
      guard.eval (S.prog.env t) s := by cases guard <;> rfl
  rw [same,hidden hi]
  exact hv

private theorem classified (h : Active D t) (hr : r ∈ H.runs t) :
    MegaMoeEightGpus.AllIn (· ≠ word c g) r ∨ ∃ s : TState Reg, ∃ u,
      s.pc ∈ [133,1613,2879] ∧
      let q : Record := ⟨syncEvs (S.prog.env t) s full 0 false u ++ regJoin t s.pc u,[]⟩
      r = q ∨ r = q.fail := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨s,z,hn⟩ := Prog.all_records run (fun s r z hn => show
    ∃ s z, Next (S.prog.env t) s r z from ⟨s,z,hn⟩) r hr
  rcases hn with hn | hn
  · rcases valid (c:=c) (g:=g) h hn with q | ⟨u,hp,eq⟩
    · exact .inl q
    exact .inr ⟨s,u,hp,.inl eq⟩
  cases hn with
  | error => exact .inl (by simp [MegaMoeEightGpus.AllIn,StepOut.fail])
  | unset _ _ _ good =>
    rcases valid (c:=c) (g:=g) h good with q | ⟨u,hp,eq⟩
    · refine .inl ⟨q.1,?_⟩
      intro st hs b hb
      rcases List.mem_append.mp hs with hs|hs
      · exact q.2 st hs b hb
      obtain rfl := List.mem_singleton.mp hs
      simp at hb
    exact .inr ⟨_,u,hp,.inr (congrArg StepOut.fail eq)⟩

private theorem join_only {s : TState Reg} {u : Told} {a : Lachesis.Access Place Empty .thread}
    (shape : let q : Record :=
        ⟨syncEvs (S.prog.env t) s full 0 false u ++ regJoin t s.pc u,[]⟩
      r = q ∨ r = q.fail)
    (h : (r.own[k]?).bind (·[j]?) = some (.acc a)) (hit : word c g ∈ a.fp) :
    k = 2 ∧ block t = c ∧ tid t/128 = g ∧ a =
      ⟨[(some t.1.val,.wg (block t) (tid t/128))],
        .rmw .weak (.wg s.pc (tid t%128) (2^128-1)) none (u.own 2)⟩ := by
  rcases shape with rfl|rfl <;> rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
    simp [syncEvs,meetEv,regJoin,StepOut.fail] at h
  all_goals subst a
  all_goals simp [Slots.slot_eq,word] at hit
  all_goals exact ⟨rfl,hit.2.1.symm,hit.2.2.symm,rfl⟩

private theorem thread_use (D : Setup S) {a : Lachesis.Access Place Empty .thread}
    (hj : ownAt H.runs t i k j = some (.acc a)) (hit : word c g ∈ a.fp) :
    Active D t ∧ k = 2 ∧ block t = c ∧ tid t/128 = g ∧
      ∃ r : Record, ∃ s : TState Reg, ∃ u : Told, (H.runs t)[i]? = some r ∧
      s.pc ∈ [133,1613,2879] ∧ MeetR r ((S.prog.env t).meet full s.meets) ⟨s.pc,0⟩ u.ins ∧
      r.own[2]? = some [.acc a] ∧ a =
        ⟨[(some t.1.val,.wg (block t) (tid t/128))],
          .rmw .weak (.wg s.pc (tid t%128) (2^128-1)) none (u.own 2)⟩ := by
  obtain ⟨r,hr,atJ⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨st,hst,ha⟩ := Option.bind_eq_some_iff.mp atJ
  have who := H.own_launch (List.mem_of_getElem? hr) (List.mem_of_getElem? hst)
    (List.mem_of_getElem? ha) (y:=.acc a) hit
  have ht : Active D t := ⟨(Option.some.inj who).symm⟩
  rcases classified (c:=c) (g:=g) (H:=H) ht (List.mem_of_getElem? hr) with off|⟨s,u,hp,eq⟩
  · exact (off.2 st (List.mem_of_getElem? hst) a (List.mem_of_getElem? ha) _ hit rfl).elim
  obtain ⟨rfl,bc,bg,one⟩ := join_only eq atJ hit
  refine ⟨ht,rfl,bc,bg,r,s,u,hr,hp,?_,?_,one⟩
  · rcases eq with rfl|rfl <;> exact ⟨0,0,rfl⟩
  rw [one]
  rcases eq with rfl|rfl <;> rfl

/-- In a stall, test the full graph, including the events absent
from the admitted restriction. A thread can wait at the preceding
warp meeting. The warpgroup update itself never blocks. -/
theorem nonblocking (D : Setup S) (H : History S) {E : Type}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host) E} {a : E}
    (graph : S.prog.ExecutesUpTo H.runs G) (hl : G.In a (word c g)) :
    G.blocks a = false := by
  cases wait : G.blocks a with
  | false => rfl
  | true =>
    obtain ⟨t,rr,k,y,he⟩ := blocks_thread wait
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (word c g) :=
      inferInstance
    rw [In,fp_own he] at hl
    cases y <;> try (simp [blocks,acc?,he] at wait; done)
    case acc b =>
      obtain ⟨_,_,_,hn,_⟩ := graph
      obtain ⟨i,j,rfl,_,hj⟩ := Prog.own_name hn he
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,one⟩ := thread_use (H:=H) D hj (lone.mem.mp hl)
      simp [blocks,acc?,he,one,Op.blocks] at wait

/-- Recover the word and the lane from the model. The only script
input is the location of the register instruction among warp meetings,
including the choice of one of the three PCs. -/
theorem events {slot : S.Thread → Nat} (D : Setup S)
    (U : Slots.Uniform (schedule f finish) (meeting f) H 1)
    (sites : ∀ t, Active D t → ∀ m pc, pc ∈ [133,1613,2879] →
      (route f t)[m]? = some (.check pc 0) → m = slot t ∧ pc = regPC (tid t/128)) :
    Events D H slot c g := by
  intro e hi hm hl
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (word c g) :=
    inferInstance
  cases he : H.X.ev e with
  | init => exact (hi ⟨_,_,he⟩).elim
  | unit i b =>
    obtain ⟨_,_,_,valid,_⟩ := H.graph
    obtain ⟨t,n,u,j,rec,b0,_,hrec,hb0,_,hb⟩ := Prog.unit_name valid he
    simp only [Lachesis.Access.mk.injEq] at hb
    obtain ⟨us,hus,hj⟩ := Option.bind_eq_some_iff.mp hb0
    rw [In,fp_unit he,hb.1] at hl
    have raw := lone.mem.mp hl
    have who := H.unit_launch (List.mem_of_getElem? hrec) (List.mem_of_getElem? hus)
      (List.mem_of_getElem? hj) raw
    have ht : Active D t := ⟨(Option.some.inj who).symm⟩
    rcases classified (c:=c) (g:=g) (H:=H) ht (List.mem_of_getElem? hrec) with off|⟨_,_,_,eq⟩
    · exact (off.1 us (List.mem_of_getElem? hus) b0 (List.mem_of_getElem? hj) _ raw rfl).elim
    rcases eq with rfl|rfl <;> simp [StepOut.fail] at hus
  | own t rr k y =>
    rw [In,fp_own he] at hl
    have hit : word c g ∈ y.fp := lone.mem.mp hl
    cases y <;> try contradiction
    case meet => simp [IsMemOp,Exec.Reads,Writes,he,acc?] at hm
    case acc a =>
      obtain ⟨i,j,rfl,hj⟩ := H.own he
      obtain ⟨ht,rfl,bc,bg,r,s,u,hr,hp,met,third,one⟩ := thread_use (H:=H) D hj hit
      have head : (route f t)[s.meets]? = some (.check s.pc 0) := by
        obtain ⟨p,atP,form⟩ := U.all D ht.launch s.meets hr ⟨_,_,_,he⟩ met
        cases p with
        | broadcast =>
          obtain ⟨v,rfl⟩ := form
          rcases Slots.access (k:=2) (j:=0) (b:=a) (Option.bind_eq_some_iff.mpr ⟨_,third,rfl⟩)
            with ⟨h,_⟩ | ⟨h,_⟩ <;> cases h
        | check =>
          obtain ⟨rfl,rfl⟩ := Offer.mk.inj (Checks.offer form met).2
          exact atP
      obtain ⟨sm,sp⟩ := sites t ht s.meets s.pc hp head
      refine ⟨t,i,u.own 2,ht,bc,bg,⟨r,u.ins,u.own 2,hr,?_,?_⟩,?_⟩
      · rwa [← sm,← sp]
      · rw [third,one,sp]
      rw [one,sp,ht.launch,bc,bg]

/-! ## The first meeting after the common prefix -/

open Init in
theorem prefix_slots (D : Setup S) (t : S.Thread) :
    let pre := (prologue D t).filterMap point
    pre.length = roleSlot t ∧ ∀ pc ∈ [133,1613,2879], Point.check pc 0 ∉ pre := by
  simp only [prologue,headerActs,loader,roleSlot,firstSlot,Init.meetings,
    Init.program,Init.init,Init.meeting,Init.seeds,List.filterMap_append,gate_points,List.filterMap_cons,
    List.filterMap_nil,picked,fixed,elect,together,point,ite_self]
  constructor
  · split_ifs <;> rfl
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  split_ifs <;> rcases hp with rfl|rfl|rfl <;> simp [point]

private theorem role_slot {tail : List Act}
    (program : f t = prologue D t ++
      together t (regPC (tid t/128)) false (regJoin t (regPC (tid t/128))) :: tail)
    (later : ∀ p ∈ [133,1613,2879], Point.check p 0 ∉ tail.filterMap point)
    (hp : pc ∈ [133,1613,2879]) (hm : (route f t)[m]? = some (.check pc 0)) :
    m = roleSlot t ∧ pc = regPC (tid t/128) := by
  let pre := (prologue D t).filterMap point
  have h : (pre ++ .check (regPC (tid t/128)) 0 :: tail.filterMap point)[m]? =
      some (.check pc 0) := by
    rw [route,program,List.filterMap_append] at hm
    exact hm
  by_cases lt : m < pre.length
  · rw [List.getElem?_append_left lt] at h
    exact ((prefix_slots D t).2 pc hp (List.mem_of_getElem? h)).elim
  rw [List.getElem?_append_right (by omega)] at h
  cases eq : m-pre.length with
  | zero =>
    rw [eq] at h
    have len : pre.length = roleSlot t := (prefix_slots D t).1
    exact ⟨by omega,(Point.check.inj (Option.some.inj h)).1.symm⟩
  | succ k =>
    rw [eq,List.getElem?_cons_succ] at h
    exact (later pc hp (List.mem_of_getElem? h)).elim

/-- In each warp the first meeting after the last cluster wait is
the one register request. Each specialized tail need only avoid these
three meeting sites. An incomplete execution uses the same proof up
to the obligation to show the word has been returned. -/
theorem protected_word (D : Setup S)
    (U : Slots.Uniform (schedule f finish) (meeting f) H 1)
    (walk : ∀ t : S.Thread, Active D t → ∃ n, Lachesis.Flow.Sim (S.prog.env t) (fun _ _ => True)
      ((script t (finish t)).plan t) n (S.prog.env t).start (f t,[]))
    (roles : ∀ t, Active D t → ∃ tail : List Act,
      f t = prologue D t ++
        together t (regPC (tid t/128)) false (regJoin t (regPC (tid t/128))) :: tail ∧
      ∀ p ∈ [133,1613,2879], Point.check p 0 ∉ tail.filterMap point)
    (all : S.prog.Executes H.runs H.X) :
    H.X.Protected (word c g) (S.prog.Complete H.runs) := by
  refine protect (slot:=roleSlot) (events D U ?_) ?_
  · intro t ht m p hp hm
    obtain ⟨tail,prog,off⟩ := roles t ht
    exact role_slot prog off hp hm
  intro hd t ht _ _
  obtain ⟨tail,prog,_⟩ := roles t ht
  obtain ⟨n,sim⟩ := walk t ht
  have code : Lachesis.Flow.Sim (S.prog.env t) (fun _ _ => True)
      ((schedule f finish t).plan t) n (S.prog.env t).start (f t,[]) :=
    reindex (fun _ => rfl) sim rfl
  have fin := U.complete D ht.launch code all hd
  obtain ⟨i,m,site⟩ := finished fin rfl (by rw [prog]; exact List.mem_append_right _ (.head _))
  exact ⟨i,m,site,fun _ _ _ h => all.own_event h⟩

end Lachesis.Backward.Main.Wg

#print axioms Lachesis.Backward.Main.Wg.finished
#print axioms Lachesis.Backward.Main.Wg.protect
#print axioms Lachesis.Backward.Main.Wg.events
#print axioms Lachesis.Backward.Main.Wg.nonblocking
#print axioms Lachesis.Backward.Main.Wg.protected_word
