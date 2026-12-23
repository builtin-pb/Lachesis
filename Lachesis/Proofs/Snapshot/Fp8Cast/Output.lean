import Proofs.Snapshot.Fp8Cast.Maximum
import Proofs.Snapshot.Fp8Cast.Main

/-! # What a complete execution computes -/

namespace Lachesis.Cast
open Front Flow Pipeline Exec

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}
  {h : Host ℓ} {inputs : Warp.Inputs ℓ program runs} {tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)}

namespace Play
variable (pl : Play h inputs tape G name) (done : ∀ (t : Thread ℓ) p a, (p,a) ∈ (story h inputs tape).w t → ∃ i r, (story h inputs tape).Row t i p a r)
  {t : Thread ℓ} {e : E}
include pl

omit pl in
/-- The bytes of a float at a named argument. -/
theorem float_at {v : Nat} (hv : v < 5) {fp : List Loc} (hb : ((ℓ.prog program).env t).bytes (.sp .global) 4 4
    ((Term.disp (.var v) 64 0).eval ((story h inputs tape).ρ t)) = some fp) : fp = gls ℓ (given ℓ t v) 4 := by
  have lt : given ℓ t v < 2^64 := by
    interval_cases v
    · exact arg_lt h 0
    · exact arg_lt h 1
    · exact arg_lt h 2
    · exact arg_lt h 3
    · exact arg_lt h 4
  have eq : (story h inputs tape).ρ t v = given ℓ t v := value_args h inputs (tape t) v (by omega)
  rw [show Term.eval ((story h inputs tape).ρ t) _ = _ from float_eval (tape t) v (by change (story h inputs tape).ρ t v < _; rw [eq]; exact lt)] at hb
  rw [(Host.bytes_global hb).1]; change gls ℓ ((story h inputs tape).ρ t v) 4 = _; rw [eq]

/-- A float only read is the launch's. -/
theorem launched {a : Nat} (ro : (a,4) ∈ readOnly ℓ) (hf : G.fp e = gls ℓ a 4) (rd : G.Reads e) : Launched ℓ G a e ∧ ∃ n, G.rv e = .num n ∧ n < 2^32 := by
  have held := h.read_only_held pl.casts ro
  have src {j} (hj : j < 4) {w} (hw : G.rf w (gl ℓ (a+j)) e) : G.IsInit w := by
    obtain ⟨ww,-,hl,-⟩ := pl.ad.wf.rf_wf _ _ _ hw
    exact pl.quiet ro hj (held_num held hj).1 hl ww
  constructor
  · refine ⟨by rw [hf]; simp [gls],fun j hj => ?_⟩
    have at_ : (gls ℓ a 4)[j]? = some (gl ℓ (a+j)) := by simp [gls,hj]
    obtain ⟨s,hs⟩ := pl.ad.wf.rf_total e _ rd (by rw [Exec.In,hf]; exact List.mem_of_getElem? at_)
    exact ⟨s,_,src hj hs,gl_loc (held_num held hj).1,by rw [hf]; exact at_,hs⟩
  · obtain ⟨n,hn,lt⟩ := number_lt pl.ad rd (fun w l hw => by
      obtain ⟨-,-,hl,hl'⟩ := pl.ad.wf.rf_wf _ _ _ hw
      rw [Exec.In,hf] at hl'
      obtain ⟨j,hj,rfl⟩ := gls_at hl'
      rw [pl.part.init (src hj hw) hl]; exact (held_num held hj).2) (fun l hl => by
      rw [hf] at hl
      obtain ⟨j,-,rfl⟩ := gls_at hl
      obtain ⟨_,_,f⟩ := gl_form (ℓ := ℓ) (a+j)
      rw [pl.part.space,f]; rfl)
    exact ⟨n,hn,by rw [hf] at lt; simpa [gls] using lt⟩

/-- A byte written once ends as written. -/
theorem last {a : Nat} (ha : (ℓ.allocLoc 1 a).isSome) (w : GlobalWrite (story h inputs tape) G name a e) (off : amax ℓ ≠ 0 → ¬(amax ℓ ≤ a ∧ a < amax ℓ + 4)) :
    Last G e (gl ℓ a) := by
  have hin : G.In e (gl ℓ a) := by
    have at_ {b k : Nat} (h' : b ≤ a ∧ a < b + k) : gl ℓ a ∈ gls ℓ b k := List.mem_map.mpr ⟨a-b,List.mem_range.mpr (by omega),by rw [Nat.add_sub_cancel' h'.1]⟩
    cases w with
    | out _ _ r _ he => exact (in_unit he).mpr (at_ r)
    | raise _ _ r o => exact (in_own o).mpr (at_ r)
    | publish _ _ r o => exact (in_own o).mpr (at_ r)
  refine ⟨w.writes,hin,fun w' hl c => ?_⟩
  have wr := (pl.ad.wf.co_wf _ _ c).2.1
  have ne : w' ≠ e := by rintro rfl; exact pl.ad.wf.co_irrefl _ c
  by_cases real : G.IsInit w'
  · exact pl.ad.co_cycle c (pl.ad.wf.co_init _ _ real w.writes ⟨_,hl,hin⟩ ne)
  · obtain ⟨some_,at_⟩ := pl.out_once (pl.global_write real wr ha hl) w ne
    exact off some_ at_

include done

/-- **The scale a thread multiplies by** is the one it loaded, or 1. -/
theorem scaled {p k : Nat} {x : Ev Loc} (o : (story h inputs tape).Own G name t p k x e) (lt : 18 < p) :
    Scale ℓ G e ((story h inputs tape).ρ t SCALE) := by
  have eq : (story h inputs tape).ρ t SCALE = if scale ℓ = 0 then one else (story h inputs tape).ρ t 18 := by
    change value (tape t) SCALE = if scale ℓ = 0 then one else value (tape t) 18
    simp only [value,ite_true,show (18 : Nat) ≠ SCALE by decide,ite_false]
  unfold Scale
  rw [eq]
  split
  · rfl
  rename_i pass
  obtain ⟨_,_,row⟩ := done t _ _ (has_factor (pl.go t) (by simp [kindOf,pass]))
  obtain ⟨fp,v,hb,hv,rfl⟩ := row.record
  obtain ⟨r,or⟩ := pl.event row (k := 0) (j := 0) rfl
  obtain rfl := float_at (h := h) (inputs := inputs) (tape := tape) (by decide) hb
  obtain ⟨_,he⟩ := Own.ev or
  obtain ⟨L,n,hn,small⟩ := pl.launched (e := r) (a := scale ℓ) (by simp [readOnly,float?,pass]) (by simp [Exec.fp,he,Ev.fp,given])
    (by simp [Exec.Reads,Exec.acc?,he,Op.mapR,Op.reads])
  refine ⟨r,or.po pl.part o (.inl lt),L,?_⟩
  have : v = .num n := by simpa [Exec.rv,Exec.acc?,he,Op.mapR,Op.rv?] using hn
  subst this
  rw [hn,show (story h inputs tape).ρ t 18 = n % 2^32 from hv,Nat.mod_eq_of_lt small]

/-- **Each element of `output` is the input's, cast.** -/
theorem element {i : Nat} (hi : i < N ℓ) : Element ℓ G i := by
  have blocks := h.blocks; have whole := h.whole
  let u : Fin ℓ.nctas := ⟨i/16384,by omega⟩
  let τ : Fin ℓ.nthreads := ⟨i%128,by rw [h.threads]; omega⟩
  let τ₀ : Fin ℓ.nthreads := ⟨0,by rw [h.threads]; decide⟩
  obtain ⟨q,hq,j,hj,eq⟩ : ∃ q < 4, ∃ j < 32, i = 16384*(i/16384) + 4096*q + 128*j + i%128 :=
    ⟨i%16384/4096,by omega,i%4096/128,by omega,by omega⟩
  -- the copy out, the store it read and the load behind it
  obtain ⟨_,_,row⟩ := done (u,τ₀) _ _ (has_ship (pl.go (u,τ₀)) hq (Scene.lead_kind (tape := tape) rfl)).1
  obtain ⟨ls,ld',f,r,w,h1,h2,of_,⟨v,hr⟩,hw⟩ := row.drains pl.part pl.cov
  have e1 := h.bytes_shared h1 (by change 17408 + 4096*(q%2) + 4096 ≤ _; omega)
  have e2 := (Host.bytes_global h2).1
  rw [show Term.eval ((story h inputs tape).ρ (u,τ₀)) (past DST (4096*q)) = _ from dst_eval h (tape (u,τ₀)) (by omega)] at e2
  have hr : G.ev r = .unit f ⟨shs u (17408 + 4096*(q%2)) 4096,.read .weak (.feed .src) v⟩ := by rw [hr,e1]; rfl
  have hw : G.ev w = .unit f ⟨gls ℓ (output ℓ + 16384*(u,τ₀).1 + 4096*q) 4096,.copy r⟩ := by rw [hw,e2]; rfl
  obtain ⟨s,os⟩ := pl.kept hq hj of_ (stage_lines q hq).2.2.2.1 τ
  obtain ⟨_,_,r0⟩ := pl.cast_row done (u,τ) hq hj (.head _)
  obtain ⟨fp,x,hb,hx,rfl⟩ := r0.record
  obtain ⟨l,ol⟩ := pl.event r0 (k := 0) (j := 0) rfl
  rw [show Term.eval ((story h inputs tape).ρ (u,τ)) _ = _ from in_eval h (tape (u,τ)) (by omega)] at hb
  obtain rfl := h.bytes_shared hb (by have := h.tid (u,τ); dsimp only at this ⊢; omega)
  obtain ⟨F,rv⟩ := pl.fetched hq hj ol hx
  have kl := keep_lines q hq j hj
  have fk : fetch q j < keep q j ∧ 18 < keep q j := ⟨(by decide : ∀ q < 4, ∀ j < 32, fetch q j < keep q j) q hq j hj,by have := stage_lines q hq; omega⟩
  have hn : 128*j + i%128 < 4096 := by omega
  have here : 17408 + 4096*(q%2) + (128*j + i%128) = outAt τ q j := by unfold outAt; dsimp only [τ]; omega
  have src : (G.fp r)[128*j + i%128]? = some (sh u (outAt τ q j)) := by
    simp only [Exec.fp,hr,shs,List.getElem?_map]
    rw [List.getElem?_range hn,Option.map_some]
    exact congrArg some (congrArg (sh u) here)
  have rd : G.Reads r := (unit_reads hr).mpr rfl
  have rf : G.rf s (sh u (outAt τ q j)) r := by
    obtain ⟨s',hs⟩ := pl.ad.wf.rf_total r _ rd (List.mem_of_getElem? src)
    have range : 17408 ≤ outAt τ q j ∧ outAt τ q j < 25600 := by rw [← here]; omega
    obtain ⟨_,eq,tw,ww⟩ := (pl.turns_out (u := u) range).source pl.ad pl.nc (.ship rfl hq (by omega) of_ hr) hs
    cases tw with
    | ship _ _ _ _ he => cases (unit_writes he).mp ww
    | @keep τ' q' j' _ hq' hj' at' o' =>
      have t1 := h.tid (u,τ'); have t2 := h.tid (u,τ)
      unfold outAt at at'; dsimp only at t1 t2
      obtain rfl : q = q' := by omega
      obtain rfl : j = j' := by omega
      obtain rfl : τ = τ' := Fin.ext (by omega)
      rwa [(o'.eq pl.part os (shs_far (by omega))).1] at hs
  have at_ : output ℓ + 16384*(u,τ₀).1 + 4096*q + (128*j + i%128) = output ℓ + i := by dsimp only [u]; omega
  have some_ : (ℓ.allocLoc 1 (output ℓ + i)).isSome := by rw [← at_]; exact h.out_some (u,τ₀) hq hn
  have num : 16384*u.val + 4096*q + 128*j + τ.val = i := by dsimp only [u,τ]; omega
  refine ⟨s,_,_,w,gl ℓ (output ℓ + i),?_,num_wv os,⟨r,128*j + i%128,f,_,hw,src,?_,rf⟩,gl_loc some_,
    pl.last some_ (.out (t := (u,τ₀)) rfl hq (by omega) of_ hw hr) fun am r => ?_,l,_,_,
    ol.po pl.part os (.inl fk.1),num ▸ F,rv,pl.scaled done os fk.2,pl.cast_value done (u,τ) hq hj⟩
  · obtain ⟨_,he⟩ := Own.ev os; simp [Exec.fp,he,Ev.fp,shs]
  · simp only [gls,List.getElem?_map]
    rw [List.getElem?_range hn,Option.map_some,at_]
  · have := (h.disjoint.2 am).1; omega

/-- Every block raises `amax`. -/
theorem raised (some_ : amax ℓ ≠ 0) (u : Fin ℓ.nctas) : ∃ e, Raises (story h inputs tape) G name u e := by
  let τ₀ : Fin ℓ.nthreads := ⟨0,by rw [h.threads]; decide⟩
  obtain ⟨_,_,row⟩ := done (u,τ₀) _ _ (has_raise (pl.go (u,τ₀)) (by simp [kindOf,some_]) (Scene.lead_kind (tape := tape) rfl))
  obtain ⟨fp,v,hb,rfl⟩ := row.record
  obtain ⟨e,o⟩ := pl.event row (k := 0) (j := 0) rfl
  obtain rfl := float_at (h := h) (inputs := inputs) (tape := tape) (by decide) hb
  exact ⟨e,τ₀,v,rfl,o⟩

/-- **`amax` ends as the maximum of its old value and every block's.** -/
theorem amax_out (T : Told ℓ runs) (met : (ℓ.prog program).Met runs) (some_ : amax ℓ ≠ 0) : Amax ℓ G := by
  obtain ⟨A,mem,U⟩ := pl.updates some_
  obtain ⟨us,nd,all,chain,first,last⟩ := U.chain pl.ad
  have raise {e} (he : e ∈ us) : ∃ u, Raises (story h inputs tape) G name u e := (mem e).mp ((all e).mp he)
  have cta {u e} (r : Raises (story h inputs tape) G name u e) : G.ctaOf e = u.val := by obtain ⟨_,_,_,o⟩ := r; exact o.cta pl.part
  have held := h.held pl.casts (amax ℓ,4) (by simp [Cast.read,float?,some_])
  have fp {e} (he : e ∈ us) : G.fp e = gls ℓ (amax ℓ) 4 := (U.act e ((all e).mp he)).1
  have at_ {j} (hj : j < 4) : gl ℓ (amax ℓ + j) ∈ gls ℓ (amax ℓ) 4 := List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  refine ⟨us,?_,fun e he => ?_,fun e he => ?_,chain,fun e he j hj => ?_⟩
  · refine (List.perm_ext_iff_of_nodup (List.Nodup.map_on (fun a ha b hb eq => ?_) nd) List.nodup_range).mpr fun c => ?_
    · obtain ⟨u,ra⟩ := raise ha; obtain ⟨u',rb⟩ := raise hb
      obtain rfl : u = u' := Fin.ext (by rw [← cta ra,← cta rb,eq])
      exact pl.raises_eq ra rb
    · rw [List.mem_range,List.mem_map]
      constructor
      · rintro ⟨e,he,rfl⟩; obtain ⟨u,r⟩ := raise he; rw [cta r]; exact u.isLt
      · intro hc
        obtain ⟨e,r⟩ := pl.raised done some_ ⟨c,hc⟩
        exact ⟨e,(all e).mpr ((mem e).mpr ⟨_,r⟩),cta r⟩
  · obtain ⟨u,r⟩ := raise he
    rw [cta r]
    obtain ⟨τ,v,l,o⟩ := r
    obtain ⟨_,ev⟩ := Own.ev o
    exact ⟨_,by simp [Exec.upd?,Exec.acc?,ev,Op.mapR],pl.block_max done T met some_ l⟩
  · have mem' := List.mem_of_mem_head? he
    refine ⟨by rw [fp mem']; simp [gls],fun j hj => ?_⟩
    obtain ⟨s,hi,hs⟩ := first e he _ (at_ hj)
    exact ⟨s,_,hi,gl_loc (held_num held hj).1,by rw [fp mem']; simp [gls,hj],hs⟩
  · have mem' := List.mem_of_getLast? he
    exact ⟨_,gl_loc (held_num held hj).1,(U.act e ((all e).mp mem')).2.2.1,by rw [Exec.In,fp mem']; exact at_ hj,fun w hw => last e he _ (at_ hj) w hw⟩

/-- `scaleInv` is stored once, whole. -/
theorem published : ∃ s v y, G.fp s = gls ℓ (scaleInv ℓ) 4 ∧ G.wv s = .num v ∧ Scale ℓ G s y ∧ Reciprocal y v ∧
    ∀ j < 4, Last G s (gl ℓ (scaleInv ℓ + j)) := by
  have pos : 0 < ℓ.nctas := by have := h.blocks; have := h.some_; have := h.whole; omega
  let t₀ : Thread ℓ := (⟨0,pos⟩,⟨0,by rw [h.threads]; decide⟩)
  obtain ⟨m1,m2⟩ := has_publish (pl.go t₀) (Scene.lead_kind (tape := tape) rfl) (by simp [kindOf,t₀])
  obtain ⟨_,_,r1⟩ := done t₀ _ _ m1
  obtain ⟨_,_,r2⟩ := done t₀ _ _ m2
  obtain ⟨-,gives⟩ := r1.record
  obtain ⟨fp,hb,rfl⟩ := r2.record
  obtain ⟨s,o⟩ := pl.event r2 (k := 0) (j := 0) rfl
  obtain rfl := float_at (h := h) (inputs := inputs) (tape := tape) (by decide) hb
  obtain ⟨_,he⟩ := Own.ev o
  have lt : (story h inputs tape).ρ t₀ 1100 < 2^32 := AluOp.gives_f32_lt gives
  refine ⟨s,_,_,by simp [Exec.fp,he,Ev.fp,given],num_wv o,pl.scaled done o (by omega),(Nat.mod_eq_of_lt lt).symm ▸ gives,fun j hj => ?_⟩
  refine pl.last (h.inv_some hj) (.publish (t := t₀) rfl rfl (by omega) o) fun am r => ?_
  have := (h.disjoint.2 am).2; omega

/-- **`scaleInv` ends as one over the scale.** -/
theorem scale_inv : ScaleInv ℓ G := by
  obtain ⟨s,v,y,fp,wv,sc,rec,last⟩ := pl.published done
  exact ⟨s,v,y,wv,sc,rec,fun j hj => ⟨_,gl_loc (h.inv_some hj),by simp [fp,gls,hj],last j hj⟩⟩

end Play

/-- **The kernel writes no other byte of global memory**, and none when the host asks for no cast. -/
theorem no_other (T : Told ℓ runs) (hr : (ℓ.prog program).Runs runs) (he : (ℓ.prog program).Executes runs G) (h : Host ℓ)
    {w : E} {l : Loc} (wr : G.Writes w) (real : ¬G.IsInit w) (hl : G.In w l) (sp : G.space l = .global) :
    ¬Skipped ℓ program ∧ ∃ p ∈ written ℓ, ∃ j < p.2, ℓ.allocLoc 1 (p.1 + j) = some l := by
  choose z run using hr.1
  choose tape _ using fun t => Flow.of_run (run t)
  obtain ⟨name,P,-⟩ := Part.full he
  have kind (t) : (kindOf ℓ t (value (tape t) 9)).noop = .skip ↔ Skipped ℓ program := by rw [T.kind t (tape t)]; exact skips h t
  have go : ∀ t, (kindOf ℓ t (value (tape t) 9)).noop ≠ .skip → ¬Skipped ℓ program := fun t no skip => no ((kind t).mpr skip)
  have heap : ∃ k b, l = .heap k b := by
    rw [P.space] at sp
    change program.V.spaceOf l = .global at sp
    cases l with
    | heap k b => exact ⟨k,b,rfl⟩
    | byte n i b =>
      rcases i with _|⟨c,_|t⟩
      · obtain ⟨_,_,_,_,_,o⟩ := arg_only (h := h) (inputs := T.inputs) P go real hl
        obtain ⟨_,he⟩ := Own.ev o
        simp [Exec.Writes,Exec.acc?,he,Op.mapR,Op.writes] at wr
      · cases sp
      · cases sp
    | _ => cases sp
  constructor
  · intro skip
    rcases seen (h := h) (inputs := T.inputs) go P real (.inl (List.ne_nil_of_mem hl)) with ⟨m,hf,obj⟩|s
    · obtain rfl : l = m := by simpa [Exec.In,hf] using hl
      obtain ⟨_,_,e⟩ := heap
      rcases obj with ⟨_,_,_,e'⟩|⟨_,e'⟩ <;> rw [e] at e' <;> cases e'
    rcases idle_seen (fun t => (kind t).mpr skip) s with ⟨_,_,_,_,-,o⟩|⟨_,_,-,o⟩ <;>
    · obtain ⟨_,he⟩ := Own.ev o
      simp [Exec.Writes,Exec.acc?,he,Op.mapR,Op.writes] at wr
  · exact issued_writes h ⟨fun t => ⟨(tape t).st,fun _ _ row => .inl ((tape t).step row)⟩,fun t => (tape t).start,
      fun t i r z row v => T.inputs row v ((tape t).prior (List.getElem?_eq_some_iff.mp row).1.le)⟩ he.upTo wr real hl heap

/-- **What every complete execution of every launch the contract admits computes.** -/
theorem kernel_output : ∀ ℓ d, decodeKernelText text = .ok d → Contract ℓ d →
    ∀ runs, (ℓ.prog d).Runs runs → (ℓ.prog d).Complete runs →
      ∀ (E : Type) (X : Exec _ E), (ℓ.prog d).Executes runs X → X.Admitted → Output ℓ d X := by
  intro ℓ d hd hc runs hr full E G he ad
  obtain rfl : d = program := by rw [decoded_program] at hd; exact (Except.ok.inj hd).symm
  have h := host hc
  have T := h.told (issued := runs) (fun _ => List.prefix_rfl) hr.later he ad
  refine ⟨fun casts => ?_,fun w l wr real hl sp => no_other T hr he h wr real hl sp⟩
  obtain ⟨tape,done⟩ := ended h T.inputs full
  obtain ⟨name,P,cov⟩ := Part.full he
  have W := Story.whole (S := story h T.inputs tape) P (.full he)
  have pl : Play h T.inputs tape G name := ⟨⟨P,ad,W.kept,casts,fun t e => casts ((skips h t).mp (by rw [← T.kind t (tape t)]; exact e)),
    T.meets h tape casts⟩,W,cov,he.coherent hr (no_nc ℓ)⟩
  exact ⟨fun i hi => pl.element done hi,pl.amax_out done T hr.2.1,pl.scale_inv done⟩

end Lachesis.Cast
