import Proofs.Snapshot.Fp8Cast.Bytes
import Proofs.Snapshot.Fp8Cast.Progress
import Proofs.Snapshot.Fp8Cast.Claim
import Proofs.Snapshot.Fp8Cast.Pipeline.Atoms

/-! # The cast is safe

Location by location: the words where threads meet, the arguments, the shared bytes in their turns, the mbarriers, and
the global bytes, read-only or written once or raised atomically. -/

namespace Lachesis.Cast
open Front Flow Pipeline Exec Protocol

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}
  {h : Host ℓ} {inputs : Warp.Inputs ℓ program runs} {tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)} {done : Prop}

/-! ## The barrier's word -/

theorem Play.bar_cell (pl : Play h inputs tape G name) (u : Fin ℓ.nctas) : G.Cell (.bar u 0) done := by
  have W := (pl.meets u).word pl.part (pl.keeps u) u.isLt
  refine .resource (by rw [pl.part.space]; rfl) (fun hm hi hl => ?_) (fun _ _ hi hj hl hl' => W.atomic hl hl' hi hj) (fun {e} hi hl op ho => ?_) (fun _ {a} hw _ hl _ => ?_) pl.ad
  · obtain ⟨t,-,⟨_,_,v,he⟩|⟨_,_,_,v,he⟩⟩ := W.acc _ hl hi <;> simp [Exec.Reads,Exec.obj,Exec.acc?,he,Op.mapR,Op.reads,Op.obj,Upd.obj,Cond.obj]
  · obtain ⟨t,-,⟨_,_,v,he⟩|⟨_,_,_,v,he⟩⟩ := W.acc _ hl hi
    · obtain ⟨s,hs,ok⟩ := W.rv_bar pl.ad (b := e) (by simp [Exec.Reads,Exec.acc?,he,Op.mapR,Op.reads]) hl
      simp only [Exec.rv,Exec.acc?,he,Op.mapR,Option.bind_some,Op.rv?,Option.getD_some] at hs
      subst hs
      simp only [Exec.acc?,he,Op.mapR,Option.mem_def,Option.some.injEq] at ho
      subst ho
      simp [Op.defined,Upd.eval,BarState.arrive,ok]
    · obtain ⟨s,hs,-⟩ := W.rv_bar pl.ad (b := e) (by simp [Exec.Reads,Exec.acc?,he,Op.mapR,Op.reads]) hl
      simp only [Exec.rv,Exec.acc?,he,Op.mapR,Option.bind_some,Op.rv?,Option.getD_some] at hs
      subst hs
      simp only [Exec.acc?,he,Op.mapR,Option.mem_def,Option.some.injEq] at ho
      subst ho
      simp [Op.defined,Cond.eval]
  · obtain ⟨s,hs,-⟩ := W.wv_bar pl.ad hw hl
    rw [hs]; rfl

theorem meet_cell (hr : (ℓ.prog program).Runs runs) (he : (ℓ.prog program).Executes runs G) (ad : G.Admitted) (c w m : Nat) :
    G.Cell (.meet c w m) done := by
  have hc := Warp.meet_counted hr.later he.upTo c w m
  exact .resource (by rw [he.space]; rfl) hc.reads hc.atomic (fun _ hl _ h => hc.defined he.upTo ad hl h) (fun _ _ hw _ hl _ => hc.owed he.upTo ad hw hl) ad

/-! ## Shared bytes -/

section
variable (pl : Play h inputs tape G name) {u : Fin ℓ.nctas} {b : Nat}
include pl

theorem Play.near (hb : 1024 ≤ b ∧ b < 25648) {e : E} : ¬G.Remote e (sh u b) := by
  rintro ⟨hm,hl,-,ne⟩
  refine ne ?_
  by_cases real : G.IsInit e
  · obtain ⟨l,v,he⟩ := real
    obtain rfl : l = sh u b := by simpa [Exec.In,Exec.fp,he,eq_comm] using hl
    simp [Exec.originCta,Exec.ctaOf,Exec.thOf,he]
  · obtain ⟨_,_,f⟩ := sh_form (u := u) hb
    rw [pl.part.home,f]
    cases pl.place real hl with
    | word fe obj =>
      rw [Exec.In,fe,List.mem_singleton,f] at hl
      rcases obj with ⟨_,_,_,h⟩|⟨_,h⟩ <;> rw [h] at hl <;> cases hl
    | param hp o => obtain ⟨_,_,f'⟩ := param_form hp ((in_own o).mp hl); rw [f] at f'; cases f'
    | shared hi fe own => rw [Exec.In,fe] at hl; rw [own,(shs_at hb hi.1 hi.2 hl).1]; rfl
    | input _ _ fe | output fe => rw [Exec.In,fe] at hl; obtain ⟨_,_,f'⟩ := gls_form hl; rw [f] at f'; cases f'

/-- Shared bytes start unwritten. -/
theorem Play.start (hb : 1024 ≤ b ∧ b < 25648) {w : E} (hi : G.IsInit w) (hl : G.In w (sh u b)) : G.wv w = .leftover := by
  obtain ⟨_,_,f⟩ := sh_form (u := u) hb
  rw [pl.part.init hi hl,f]; rfl

theorem Play.in_cell (hb : 1024 ≤ b ∧ b < 17408) : G.Cell (sh u b) done :=
  (pl.turns_in hb).cell pl.ad pl.nc (fun hi hl => .inl (pl.start (by omega) hi hl)) (fun {n e} t rd => by
    cases t with
    | fill _ _ _ _ he => cases (unit_reads he).mp rd
    | @fetch τ q i _ _ _ _ _ o => have := h.tid (u,τ); exact pl.shared_num (.inl (by unfold inAt; dsimp only at this; omega)) (own_fp o) rd) (pl.near (by omega))

theorem Play.out_cell (hb : 17408 ≤ b ∧ b < 25600) : G.Cell (sh u b) done :=
  (pl.turns_out hb).cell pl.ad pl.nc (fun hi hl => .inl (pl.start (by omega) hi hl)) (fun {n e} t rd => by
    cases t with
    | keep _ _ _ o => cases (own_reads o).mp rd
    | ship _ _ _ _ he => exact pl.shared_num (.inl (by omega)) (unit_fp he) rd) (pl.near (by omega))

theorem Play.staging_cell (some_ : amax ℓ ≠ 0) (hb : 25632 ≤ b ∧ b < 25648) : G.Cell (sh u b) done :=
  (pl.turns_staging some_ hb).cell pl.ad pl.nc (fun hi hl => .inl (pl.start (by omega) hi hl)) (fun {n e} t rd => by
    cases t with
    | save _ _ o => cases (own_reads o).mp rd
    | peek _ _ o => exact pl.shared_num (.inr ⟨some_,by omega⟩) (own_fp o) rd) (pl.near (by omega))

/-! ## The mbarriers -/

/-- The end of a stage's mbarrier comes after all else that touches it. -/
theorem Play.dropped {q : Nat} (hq : q < 4) {v e : E} (hv : Drops (story h inputs tape) G name u q v) (at_ : AtGate (story h inputs tape) G name u q e)
    (ne : e ≠ v) : G.Cause e v := by
  obtain ⟨τ,w,lead,ov⟩ := hv
  obtain ⟨_,vv⟩ := Own.ev ov
  have st := stage_lines q hq
  have own {τ' p k x} (o : (story h inputs tape).Own G name (u,τ') p k x e) (lt : p < 1053) : G.Cause e v := by
    obtain ⟨_,he⟩ := Own.ev o
    exact pl.ad.base_cause (pl.path o ov rfl (.inr ⟨1053,by simp [meetsAt,bars],lt,by omega⟩)) (proxy_own he) (proxy_own vv)
  cases at_ with
  | make _ o => exact own o (by omega)
  | drop o =>
    obtain ⟨τ',w',lead',o⟩ := o
    obtain rfl := Fin.ext (lead.trans lead'.symm)
    exact (ne (o.eq pl.part ov (gate_off hq)).1).elim
  | test o => exact own o (by omega)
  | await o => obtain ⟨_,_,o⟩ := o; exact own o (by omega)
  | @pay i o =>
    cases i with
    | some τ' =>
      obtain ⟨_,o⟩ := o
      refine own o ?_
      unfold payLine
      split
      · omega
      · interval_cases q <;> decide
    | none =>
      obtain ⟨w,y,oy⟩ := pl.waited hq ov (by omega)
      have path := (pl.signal_path hq o ⟨τ,w,oy⟩).trans (pl.path oy ov rfl (.inl ⟨rfl,by omega⟩))
      obtain ⟨_,_,_,_,_,hs⟩ := o
      exact pl.ad.base_cause path (by simp [Exec.proxy,hs,Access.signal,Op.operand?,Op.obj,Upd.obj]) (proxy_own vv)

/-- A payment finds the first phase open. -/
theorem Play.pay_open {q : Nat} (hq : q < 4) {i} {a : E} (ha : Pays (story h inputs tape) G name u q i a) : ∃ s : MbState, G.rv a = .mbar s ∧ s.phase = 0 ∧
    ((Upd.mb ((batch ℓ.nthreads).weight i) ((batch ℓ.nthreads).bytes i)).eval (G.rv a)).isSome := by
  obtain ⟨_,_,_,_,_,lt,o,-⟩ := pays_late hq ha
  exact (pl.paid hq pl.whole pl.cov o lt).2 i a ha

theorem Play.gate_cell (hb : 25600 ≤ b ∧ b < 25632) {e : E} (real : ¬G.IsInit e) (hl : G.In e (sh u b)) : G.Cell (sh u b) done := by
  obtain ⟨q,hq,hg⟩ : ∃ q < 4, sh u b ∈ Cast.gate u q :=
    ⟨(b-25600)/8,by omega,(mem_shs (by omega) (by omega)).mpr ⟨rfl,by omega,by omega⟩⟩
  obtain ⟨τ,z,lead,oz⟩ : ∃ (τ : Fin ℓ.nthreads) (z : E), τ.val = 0 ∧ (story h inputs tape).Own G name (u,τ) (24+2*q) 0 (.acc ⟨Cast.gate u q,.fresh parties⟩) z := by
    obtain ⟨-,⟨τ,l,o⟩|⟨_,_,_,_,_,lt,o,-⟩⟩ := (pl.at_gate hq real hg hl).late hq
    · exact ⟨τ,_,l,o⟩
    · exact pl.maker hq pl.whole o lt
  have one {τ' : Fin ℓ.nthreads} {x : E} (l : τ'.val = 0) (o : (story h inputs tape).Own G name (u,τ') (24+2*q) 0 (.acc ⟨Cast.gate u q,.fresh parties⟩) x) : x = z := by
    obtain rfl := Fin.ext (lead.trans l.symm); exact (o.eq pl.part oz (gate_off hq)).1
  have at_ {x} (real : ¬G.IsInit x) (fx : G.fp x = Cast.gate u q) := pl.at_gate hq real hg (show sh u b ∈ G.fp x from fx ▸ hg)
  obtain ⟨_,_,form⟩ := sh_form (u := u) (a := b) (by omega)
  refine mbarrier_cell (V := Drops (story h inputs tape) G name u q) (pay := Pays (story h inputs tape) G name u q) pl.ad pl.nc (own_acc oz)
    (by obtain ⟨_,he⟩ := Own.ev oz; simp [Exec.fp,he,Ev.fp]) hg (fun x real l hl hin => ?_) (fun i a ha => ?_)
    (fun x real fx ne => (pl.made hq oz (at_ real fx)).resolve_left fun ⟨_,l,o⟩ => ne (one l o)) (fun v x hv real fx => pl.dropped hq hv (at_ real fx))
    (fun w hi l hl hin => ?_) (by rw [pl.part.space,form]; rfl) (pl.near (by omega))
  · have t := pl.at_gate hq real hl hin
    refine Classical.or_iff_not_imp_left.mpr fun ne => ⟨(t.late hq).1,?_⟩
    cases t with
    | make l o => exact (ne (one l o)).elim
    | drop o => obtain ⟨_,_,_,o'⟩ := id o; exact .drop o (own_acc o')
    | pay o => exact .pay o
    | test o => exact .test (own_acc o)
    | await o => obtain ⟨_,_,o⟩ := o; exact .wait (own_acc o)
  · obtain ⟨s,rv,-,ok⟩ := pl.pay_open hq ha
    exact ⟨_,_,s,(pays_act ha).2,rv,ok⟩
  · obtain ⟨b,lo,hi',rfl⟩ := gate_far hl; exact pl.start (by omega) hi hin

end

/-! ## Global bytes -/

theorem GlobalWrite.writes {S : Story ℓ program runs} {a : Nat} {e : E} (w : GlobalWrite S G name a e) : G.Writes e := by
  cases w with
  | out _ _ _ _ he => simp [Exec.Writes,Exec.acc?,he,Op.writes]
  | raise _ _ _ o => obtain ⟨_,he⟩ := Own.ev o; simp [Exec.Writes,Exec.acc?,he,Op.mapR,Op.writes]
  | publish _ _ _ o => obtain ⟨_,he⟩ := Own.ev o; simp [Exec.Writes,Exec.acc?,he,Op.mapR,Op.writes]

theorem Host.read_only_held (h : Host ℓ) (casts : ¬Skipped ℓ program) {p : Nat × Nat} (hp : p ∈ readOnly ℓ) : Held ℓ program p := by
  simp only [readOnly,List.cons_append,List.mem_cons,List.mem_append] at hp
  rcases hp with rfl|hp|hp
  · exact h.held casts _ (.head _)
  · exact h.held casts _ (by simp [Cast.read,hp])
  · exact h.flag _ hp

/-- What the kernel writes lies apart. -/
theorem Host.disjoint (h : Host ℓ) : (output ℓ + N ℓ ≤ scaleInv ℓ ∨ scaleInv ℓ + 4 ≤ output ℓ) ∧
    (amax ℓ ≠ 0 → (output ℓ + N ℓ ≤ amax ℓ ∨ amax ℓ + 4 ≤ output ℓ) ∧ (scaleInv ℓ + 4 ≤ amax ℓ ∨ amax ℓ + 4 ≤ scaleInv ℓ)) := by
  have apart := h.apart
  unfold written float? Apart at apart
  split at apart <;> simp_all

/-- The blocks' updates of `amax`. -/
def Raises (S : Story ℓ program runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc) (u : Fin ℓ.nctas) (e : E) : Prop :=
  ∃ τ v, τ.val = 0 ∧ S.Own G name (u,τ) 1093 0 (.acc ⟨gls ℓ (amax ℓ) 4,.rmw (.strong (.relaxed,.relaxed) .gpu)
    (.atom (.alu (.max 32 true)) [S.ρ (u,τ) 1088 % 2^32] 4) (some .ret) v⟩) e

theorem gls_far {a k c w m : Nat} : Loc.meet c w m ∉ gls ℓ a k := fun hm => by
  obtain ⟨j,-,eq⟩ := gls_at hm
  obtain ⟨_,_,f⟩ := gl_form (ℓ := ℓ) (a+j)
  rw [f] at eq; cases eq

section
variable (pl : Play h inputs tape G name) {u : Fin ℓ.nctas}
include pl

theorem Play.raises_eq {e f : E} (he : Raises (story h inputs tape) G name u e) (hf : Raises (story h inputs tape) G name u f) : e = f := by
  obtain ⟨τ,_,l,o⟩ := he; obtain ⟨τ',_,l',o'⟩ := hf
  obtain rfl := Fin.ext (l.trans l'.symm)
  exact (o.eq pl.part o' fun _ _ _ => gls_far).1

/-- **The updates of `amax` stand in a line.** -/
theorem Play.updates (some_ : amax ℓ ≠ 0) : ∃ A : Finset E, (∀ e, e ∈ A ↔ ∃ u, Raises (story h inputs tape) G name u e) ∧ G.Updates (gls ℓ (amax ℓ) 4) A := by
  classical
  have fin : {e | ∃ u, Raises (story h inputs tape) G name u e}.Finite := by
    rw [show {e | ∃ u, Raises (story h inputs tape) G name u e} = ⋃ u, {e | Raises (story h inputs tape) G name u e} by ext; simp]
    exact Set.finite_iUnion fun u => Set.Subsingleton.finite fun _ h' _ h'' => pl.raises_eq h' h''
  refine ⟨fin.toFinset,by simp,?_⟩
  have mem {e} : e ∈ fin.toFinset ↔ ∃ u, Raises (story h inputs tape) G name u e := by simp
  have held := h.held pl.casts (amax ℓ,4) (by simp [Cast.read,float?,some_])
  have all : ∀ j < 4, (ℓ.allocLoc 1 (amax ℓ + j)).isSome := fun j hj => (held_num held (j := j) hj).1
  refine ⟨by simp [gls],fun a ha => ?_,fun a ha b hb => ?_,fun w l hw real hl hin => ?_,fun w l hi hl hin => ?_,fun a ha ⟨n,hn⟩ => ?_⟩
  · obtain ⟨u,τ,v,-,o⟩ := mem.mp ha
    obtain ⟨_,he⟩ := Own.ev o
    exact ⟨by simp [Exec.fp,he,Ev.fp],by simp [Exec.Reads,Exec.acc?,he,Op.mapR,Op.reads],by simp [Exec.Writes,Exec.acc?,he,Op.mapR,Op.writes],own_real o⟩
  · obtain ⟨u,τ,v,-,o⟩ := mem.mp ha; obtain ⟨u',τ',v',-,o'⟩ := mem.mp hb
    obtain ⟨_,he⟩ := Own.ev o; obtain ⟨_,he'⟩ := Own.ev o'
    exact (MorallyStrong.of_acc he he' (.inr ⟨by simp [Exec.ScopeIncludes,Exec.scope?,Exec.acc?,he,Op.mapR,Op.scope?],
      by simp [Exec.ScopeIncludes,Exec.scope?,Exec.acc?,he',Op.mapR,Op.scope?]⟩)).atomic
  · obtain ⟨j,hj,rfl⟩ := gls_at hl
    have apart := h.disjoint.2 some_
    cases pl.global_write real hw (all j hj) hin with
    | @out t q _ _ _ _ hq at_ => have := h.cta t; omega
    | @raise t v lead _ _ o => exact mem.mpr ⟨t.1,t.2,v,lead,o⟩
    | publish _ _ at_ => omega
  · obtain ⟨j,hj,rfl⟩ := gls_at hl
    rw [pl.part.init hi hin]
    exact (held_num held (j := j) hj).2
  · obtain ⟨u,τ,v,-,o⟩ := mem.mp ha
    obtain ⟨_,he⟩ := Own.ev o
    simp only [Exec.rv,Exec.acc?,he,Op.mapR,Option.bind_some,Op.rv?,Option.getD_some] at hn
    subst hn
    exact ⟨_,by simp only [Exec.wv,Exec.acc?,he,Op.mapR,Upd.eval,Option.getD_some]; rfl⟩

/-- A byte of `output` is written once. -/
theorem Play.out_once {a : Nat} {e x : E} (he : GlobalWrite (story h inputs tape) G name a e) (hx : GlobalWrite (story h inputs tape) G name a x)
    (hne : e ≠ x) : amax ℓ ≠ 0 ∧ amax ℓ ≤ a ∧ a < amax ℓ + 4 := by
  have apart := h.disjoint
  cases he with
  | raise _ some_ at_ => exact ⟨some_,at_⟩
  | @out t q f r v lead hq at_ o hw _ =>
    have ct := h.cta t
    cases hx with
    | raise _ some_ at_ => exact ⟨some_,at_⟩
    | publish _ _ at' => omega
    | @out t' q' f' r' v' lead' hq' at' o' hw' _ =>
      have ct' := h.cta t'
      obtain rfl : t = t' := Prod.ext (Fin.ext (by omega)) (Fin.ext (lead.trans lead'.symm))
      obtain rfl : q = q' := by omega
      obtain rfl := (o.eq pl.part o' (by simp [Ev.fp])).1
      exact (hne ((story h inputs tape).unit_eq pl.part hw hw' rfl)).elim
  | @publish t lead home at_ o =>
    cases hx with
    | raise _ some_ at_ => exact ⟨some_,at_⟩
    | @out t' _ _ _ _ _ _ at' => have := h.cta t'; omega
    | @publish t' lead' home' at' o' =>
      obtain rfl : t = t' := Prod.ext (Fin.ext (home.trans home'.symm)) (Fin.ext (lead.trans lead'.symm))
      exact (hne (o.eq pl.part o' fun _ _ _ => gls_far).1).elim

theorem Play.global_cell {a : Nat} (ha : (ℓ.allocLoc 1 a).isSome) : G.Cell (gl ℓ a) done := by
  obtain ⟨_,_,form⟩ := gl_form (ℓ := ℓ) a
  have space : G.space (gl ℓ a) = .global := by rw [pl.part.space,form]; rfl
  by_cases ro : ∃ p ∈ readOnly ℓ, ∃ j < p.2, gl ℓ a = gl ℓ (p.1 + j)
  · obtain ⟨p,hp,j,hj,eq⟩ := ro
    have some_ := (held_num (h.read_only_held pl.casts hp) hj).1
    obtain rfl := gl_inj ha some_ eq
    have start {w} (hi : G.IsInit w) (hl : G.In w (gl ℓ (p.1+j))) : ∃ n, G.wv w = .num n := by
      rw [pl.part.init hi hl]; exact (held_num (h.read_only_held pl.casts hp) hj).2
    have quiet {e} (real : ¬G.IsInit e) (hl : G.In e (gl ℓ (p.1+j))) : ¬G.Writes e := fun wr => real (pl.quiet hp hj ha hl wr)
    refine .read_only (by simp [space]) start (fun {e} real hl => ?_) (fun {e} real hl rd => ?_) pl.ad
    · rcases pl.global_use real ha hl with ⟨_,_,hd,hw,-⟩|w
      · exact ⟨hd,hw⟩
      · exact (quiet real hl w.writes).elim
    · rcases pl.global_use real ha hl with ⟨p',hp',_,_,all⟩|w
      · refine number pl.ad rd fun w l hf => ?_
        obtain ⟨hw,-,hin,hl'⟩ := pl.ad.wf.rf_wf _ _ _ hf
        obtain ⟨i,hi,rfl⟩ := all l hl'
        obtain ⟨some_,num⟩ := held_num (h.read_only_held pl.casts hp') hi
        have init := pl.quiet hp' hi some_ hin hw
        rw [pl.part.init init hin]; exact num
      · exact (quiet real hl w.writes).elim
  -- every access writes; two of one byte are updates of `amax`
  have write {e} (real : ¬G.IsInit e) (hl : G.In e (gl ℓ a)) : GlobalWrite (story h inputs tape) G name a e :=
    (pl.global_use real ha hl).resolve_left fun ⟨p,hp,_,_,all⟩ => ro (let ⟨i,hi,eq⟩ := all _ hl; ⟨p,hp,i,hi,eq⟩)
  have loc (some_ : amax ℓ ≠ 0) (at_ : amax ℓ ≤ a ∧ a < amax ℓ + 4) : gl ℓ a ∈ gls ℓ (amax ℓ) 4 :=
    List.mem_map.mpr ⟨a - amax ℓ,List.mem_range.mpr (by omega),by rw [Nat.add_sub_cancel' at_.1]⟩
  refine .numbers pl.ad (fun {e x} hne hw hm hi hj hl hl' => ?_) (fun {e} hi hw hl => ?_) (fun {w} hi hl => ?_) (fun {r w} hf => ?_)
    (fun {e} hi hm hl op ho => ?_) (fun _ _ _ _ => by simp [space]) (fun {e} hr => by obtain ⟨-,-,s,-⟩ := hr; simp [space] at s)
  · have we := write hi hl; have wx := write hj hl'
    obtain ⟨some_,at_⟩ := pl.out_once we wx hne
    obtain ⟨A,-,U⟩ := pl.updates some_
    exact .inl (U.atomic _ (U.only _ _ we.writes hi (loc some_ at_) hl) _ (U.only _ _ wx.writes hj (loc some_ at_) hl'))
  · cases write hi hl with
    | @out t _ _ _ _ _ _ _ _ he hr => obtain ⟨n,hn⟩ := pl.shared_num (u := t.1) (.inl (by omega)) (unit_fp hr) ((unit_reads hr).mpr rfl); exact ⟨n,by simp [Exec.wv,Exec.acc?,he,hn]⟩
    | raise _ some_ at_ _ =>
      obtain ⟨A,-,U⟩ := pl.updates some_
      have mem := U.only _ _ hw hi (loc some_ at_) hl
      exact U.num _ mem (U.read_num pl.ad _ mem)
    | publish _ _ _ o => exact ⟨_,num_wv o⟩
  · rw [pl.part.init hi hl,form]
    simp only [KLaunch.init,Loc.init]
    split
    · exact .inr ⟨_,rfl⟩
    · exact .inl rfl
  · obtain ⟨hw,rd,hl,hl'⟩ := pl.ad.wf.rf_wf _ _ _ hf
    cases write rd.not_init hl' with
    | out _ _ _ _ he => cases (unit_reads he).mp rd
    | publish _ _ _ o => cases (own_reads o).mp rd
    | raise _ some_ at_ _ =>
      obtain ⟨A,-,U⟩ := pl.updates some_
      by_cases hi : G.IsInit w
      · exact U.start _ _ hi (loc some_ at_) hl
      · have mem := U.only _ _ hw hi (loc some_ at_) hl
        exact U.num _ mem (U.read_num pl.ad _ mem)
  · cases write hi hl with
    | out _ _ _ _ he => simp only [Exec.acc?,he,Option.mem_def,Option.some.injEq] at ho; subst ho; rfl
    | publish _ _ _ o => obtain ⟨_,he⟩ := Own.ev o; simp only [Exec.acc?,he,Op.mapR,Option.mem_def,Option.some.injEq] at ho; subst ho; rfl
    | raise _ some_ at_ o =>
      obtain ⟨A,-,U⟩ := pl.updates some_
      obtain ⟨_,he⟩ := Own.ev o
      obtain ⟨n,hn⟩ := U.read_num pl.ad _ (U.only _ _ (write hi hl).writes hi (loc some_ at_) hl)
      simp only [Exec.rv,Exec.acc?,he,Op.mapR,Option.bind_some,Op.rv?,Option.getD_some] at hn
      simp only [Exec.acc?,he,Op.mapR,Option.mem_def,Option.some.injEq] at ho
      subst hn ho; rfl

end

/-! ## Arguments -/

section Arguments
variable (P : Pipeline.Part program runs G name) (go : ∀ t, (kindOf ℓ t (value (tape t) 9)).noop ≠ .skip → ¬Skipped ℓ program)
include P go h inputs

omit P go inputs in
theorem param_at {t : Thread ℓ} {al k a : Nat} {fp : List Loc} (hb : ((ℓ.prog program).env t).bytes (.sp .param) al k a = some fp)
    {l : Loc} (hl : l ∈ fp) : (∃ n b, l = .byte n none b) ∧ ∃ n, ℓ.init program l = .num n := by
  obtain ⟨j,-,hj⟩ := bytes_mem hb hl
  have hj : (program.vars ℓ.dyn).locate t.1 t.2 .param 1 (a+j) = some l := hj
  rw [program.vars_locate _ (sp := .param) (by decide)] at hj
  obtain ⟨v,hv,hj⟩ := List.exists_of_findSome?_eq_some hj
  split at hj <;> [skip; cases hj]
  have sp : v.space = .param := by simpa using (List.mem_filter.mp hv).2
  rw [sp] at hj
  obtain rfl := (Option.some.inj hj).symm
  obtain ⟨n,-,eq⟩ := Warp.param_init h.admits (d := program) (v := v) hv (a + j - v.base)
  exact ⟨⟨_,_,rfl⟩,n,eq⟩

/-- Only loads of arguments touch an argument's byte. -/
theorem arg_only {e : E} (real : ¬G.IsInit e) {n : String} {b : Nat} (hl : G.In e (.byte n none b)) :
    ∃ t i fp v, ((ℓ.prog program).env t).bytes (.sp .param) 8 8 (slot i) = some fp ∧ (story h inputs tape).Own G name t i 0 (ld fp v) e := by
  cases place (h := h) (inputs := inputs) go P real hl with
  | word fe obj =>
    rw [Exec.In,fe,List.mem_singleton] at hl
    rcases obj with ⟨_,_,_,h⟩|⟨_,h⟩ <;> rw [h] at hl <;> cases hl
  | param hp o => exact ⟨_,_,_,_,hp,o⟩
  | shared hi fe _ => rw [Exec.In,fe] at hl; obtain ⟨_,_,f⟩ := shs_form hi hl; cases f
  | input _ _ fe | output fe => rw [Exec.In,fe] at hl; obtain ⟨_,_,f⟩ := gls_form hl; cases f

theorem arg_cell (ad : G.Admitted) {t : Thread ℓ} {i : Nat} {fp : List Loc} (hp : ((ℓ.prog program).env t).bytes (.sp .param) 8 8 (slot i) = some fp)
    {l : Loc} (hl : l ∈ fp) : G.Cell l done := by
  obtain ⟨⟨n,b,rfl⟩,-⟩ := param_at (h := h) hp hl
  have start {t : Thread ℓ} {i : Nat} {fp : List Loc} (hp : ((ℓ.prog program).env t).bytes (.sp .param) 8 8 (slot i) = some fp) {l : Loc} (hl : l ∈ fp)
      {w : E} (hi : G.IsInit w) (hin : G.In w l) : ∃ n, G.wv w = .num n := by
    obtain ⟨-,n,eq⟩ := param_at (h := h) hp hl
    exact ⟨n,by rw [P.init hi hin,eq]⟩
  have quiet {e} (real : ¬G.IsInit e) {n b} (hl : G.In e (.byte n none b)) : G.Data e ∧ ¬G.Writes e := by
    obtain ⟨_,_,_,_,_,o⟩ := arg_only (h := h) (inputs := inputs) P go real hl
    obtain ⟨_,he⟩ := Own.ev o
    exact ⟨.read he,by simp [Exec.Writes,Exec.acc?,he,Op.mapR,Op.writes]⟩
  refine .read_only (by rw [P.space]; change ¬(program.V.spaceOf (.byte n none b) = .shared ∨ program.V.spaceOf (.byte n none b) = .tmem); simp only [Vars.spaceOf]; split <;> simp) (start hp hl) (fun real hl => quiet real hl)
    (fun {e} real hl rd => number ad rd fun w l hf => ?_) ad
  obtain ⟨hw,-,hin,hl'⟩ := ad.wf.rf_wf _ _ _ hf
  obtain ⟨_,_,fp',_,hp',o⟩ := arg_only (h := h) (inputs := inputs) P go real hl
  have mem := (in_own o).mp hl'
  obtain ⟨⟨_,_,rfl⟩,-⟩ := param_at (h := h) hp' mem
  exact start hp' mem (by by_contra real'; exact (quiet real' hin).2 hw) hin

end Arguments

end Lachesis.Cast
