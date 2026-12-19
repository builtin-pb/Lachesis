import Proofs.SealKV.Thread
import Proofs.SealKV.Stores
import Proofs.Exist.Decoded

namespace Lachesis.SealKV

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {sh : Shape}

/-- Parameter reads and initialized noncoherent inputs recover the host's
words in every admitted execution. The independently checked store
addresses exclude all other sources of these bytes. -/
private theorem reads (hd : Decoded d) (hc : Contract ℓ d sh)
    {runs : Thread ℓ → List (StepOut Loc)} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hx : (ℓ.prog d).Executes runs X) (had : X.Admitted)
    (hu : ∀ t, ∀ r ∈ runs t, r.unit = [])
    (hw : ∀ t i k j fp (o : Op Empty .thread), (i,k,j,.acc ⟨fp,o⟩) ∈ positions (runs t) →
      o.writes → ∀ l ∈ fp, OutputByte ℓ l)
    (t : Thread ℓ) (r : StepOut Loc) (hr : r ∈ runs t) : Reads ℓ d r := by
  constructor
  · rintro i q o k w n hq hk hl rfl
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
    exact load_param hx had hc.admits hd.paramNames _ hu hw hq
      (fun b h => by
        obtain ⟨_,_,hh⟩ := h
        obtain ⟨_,_,_,_,_,he⟩ := allocLoc_byte hh
        cases he)
      (mem_positions hj) hl
  · intro st hst fp v hev a n w hload hlen hloc hnot hh
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hst
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hev
    obtain ⟨e,he⟩ := hx.own_event (t := t) (i := i) (k := k) (j := j) (x := .acc ⟨fp,.nc v⟩)
      (by simp [ownAt,hi,hk,hj])
    have hsrc := rf_init hx had (OutputByte ℓ) hu hw (r := e)
      (fun l hl => hnot l (by simpa [Exec.In,Exec.fp,he,Ev.fp] using hl))
    obtain ⟨y,rfl,hy⟩ := nc_holds hx.upTo had hc.admits he hloc hh hsrc
    change n = y % 2^(8*fp.length) at hload
    rw [show 2^(8*fp.length) = 256^fp.length by rw [pow_mul]; rfl] at hload
    exact hload.trans hy

/-- Every admitted prefix reads the launch's arguments and its
initialized workspace words. -/
theorem launch_reads (hdec : decodeKernelText text = .ok d) (hc : Contract ℓ d sh)
    {runs : Thread ℓ → List (StepOut Loc)} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hR : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).Executes runs X) (had : X.Admitted) :
    ∀ t r, r ∈ runs t → Reads ℓ d r := by
  have hd := Decoded.of hdec
  exact reads hd hc hx had (runs_units hd.calm hR.later) (output_stores hdec hd hc hR.later hx had)

/-- Every memory record of such a prefix has its lane's footprint. -/
theorem launch_footprint (hdec : decodeKernelText text = .ok d) (hc : Contract ℓ d sh)
    {runs : Thread ℓ → List (StepOut Loc)} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hR : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).Executes runs X) (had : X.Admitted) :
    ∀ t r, r ∈ runs t → Footprint ℓ d t r := by
  intro t
  obtain ⟨_,g⟩ := hR.1 t
  exact (thread (Decoded.of hdec) hc t g (launch_reads hdec hc hR hx had t)).2.1

/-- The narrow merge leaves every non-split row untouched, including
rows the decoder already wrote directly. This holds for admitted prefixes. -/
theorem non_split_preserved (hdec : decodeKernelText text = .ok d) (hc : Contract ℓ d sh)
    {runs : Thread ℓ → List (StepOut Loc)} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hR : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).Executes runs X) (had : X.Admitted)
    {r j : Nat} (hs : ¬ splitRow ℓ r) (hj : j < 256)
    {l : Loc} (hl : ℓ.allocLoc 1 (outAddr ℓ r + j) = some l)
    {e : E} (hni : ¬ X.IsInit e) (hw : X.Writes e) : ¬ X.In e l := by
  intro hin
  have events := hx
  obtain ⟨_, _, _, names, _, _, _, _, _⟩ := events
  have hd := Decoded.of hdec
  rcases Prog.event_cases names (no_unit_of (runs_units hd.calm hR.later)) e with
    ⟨_, _, he⟩ | ⟨t, i, k, p, ev, hpos, _, he⟩
  · exact hni ⟨_, _, he⟩
  cases ev with
  | acc a =>
    obtain ⟨fp, o⟩ := a
    have hwrite : o.writes := by simpa [Exec.Writes, Exec.acc?, he] using hw
    have hmem : l ∈ fp := by simpa [Exec.In, Exec.fp, he, Ev.fp] using hin
    obtain ⟨rec, st, hrec, hst, hev, _⟩ := positions_pair hpos hpos
    obtain ⟨hsplit, b, hb, hbyte⟩ :=
      (launch_footprint hdec hc hR hx had t rec (List.mem_of_getElem? hrec)
        st (List.mem_of_getElem? hst) fp o (List.mem_of_getElem? hev) l hmem).2 hwrite
    have haddr := KLaunch.allocLoc_inj hl hbyte
    have hlinear := row_lane t
    have hlane : lane t < 32 := Nat.mod_lt _ (by decide)
    have hr : r = row t := by unfold outAddr at haddr; omega
    exact hs (hr.symm ▸ hsplit)
  | _ => simp [Exec.Writes, Exec.acc?, he] at hw

private theorem cancel_free (hd : Decoded d) {runs : Thread ℓ → List (StepOut Loc)}
    (hR : (ℓ.prog d).Runs runs) {t i c} (h : (ℓ.prog d).Cancels runs t i c) : False := by
  obtain ⟨r,j,hpos,_⟩ := h
  have hm := ownAt_mem (runs := runs) (t := t) hpos
  obtain ⟨rec,st,hrec,hst,hev,_⟩ := positions_pair hm hm
  obtain ⟨_,g⟩ := hR.1 t
  obtain ⟨x,_⟩ := of_run g
  have hv := x.step hrec
  rcases hv.calm_cases hd.calm with rfl | ⟨_,_,_,_,hstep,hkind⟩
  · simp at hst
  · rcases hkind with ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | rfl <;>
      simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hstep <;>
      casesm* (∃ _, _), (_ ∧ _) <;> subst_vars <;>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hst <;> subst st
    all_goals
      have hp := List.mem_of_getElem? hev
      simp at hp

/-- A complete run of this code has an exited tape for every lane,
since no decoded instruction issues a cancellation. -/
theorem exited_tape (hd : Decoded d) {runs : Thread ℓ → List (StepOut Loc)}
    (hR : (ℓ.prog d).Runs runs) (hc : (ℓ.prog d).Complete runs) (t : Thread ℓ) :
    ∃ x : Tape (env ℓ d t) (runs t), Exited (env ℓ d t) (x.st (runs t).length) := by
  obtain ⟨s,g,hex⟩ := hc t
  obtain ⟨x,he⟩ := of_run g
  refine ⟨x, he.symm ▸ ?_⟩
  rcases hex with h | ⟨u,i,h⟩
  · exact h
  · exact (cancel_free hd hR h).elim

private theorem safe (hdec : decodeKernelText text = .ok d) (hc : Contract ℓ d sh) :
    (ℓ.prog d).Safe := by
  have hd := Decoded.of hdec
  refine Sep.prog_safe (Own ℓ) (ReadOnly ℓ d) (40*sh.warps+88) hd.calm (fun _ h => h.1) ?_
  intro runs issued hR hL hpre _ _ E X hx had
  have hu := runs_units hd.calm hL
  have hw := output_stores hdec hd hc hL hx had
  have each (t : Thread ℓ) : (runs t).length ≤ 40*sh.warps+88 ∧
      (∀ r ∈ runs t, Footprint ℓ d t r) ∧
      ∀ z, Run (env ℓ d t) (env ℓ d t).start (runs t) z →
        Exited (env ℓ d t) z ∨ ∃ r z', Valid (env ℓ d t) z r z' := by
    obtain ⟨z,g⟩ := hR t
    have hp := fun r hr => reads hd hc hx had hu hw t r ((hpre t).subset hr)
    obtain ⟨hn,hfp,_⟩ := thread hd hc t g hp
    exact ⟨hn,hfp,fun z hz => (thread hd hc t hz hp).2.2⟩
  have hglob (t : Thread ℓ) : (env ℓ d t).Unaliased (.sp .global) :=
    window_unaliased hd.noShared hd.names _ _ (.inr rfl)
  have hparam (t : Thread ℓ) : (env ℓ d t).Unaliased (.sp .param) :=
    window_unaliased hd.noShared hd.names _ _ (.inl rfl)
  obtain ⟨ev,apart⟩ := Runs.sep hR hd.calm (by
    intro t g sp k ds a hm
    have hsp : sp = .sp .param := hd.lineOK _ hm
    subst sp
    exact hparam t) (by
    intro t g sp k a xs hm
    have hsp : sp = .sp .global := (hd.stores _ hm).2
    subst sp
    exact hglob t) hglob
  have fp : ∀ t i k j p (o : Op Empty .thread), (i,k,j,.acc ⟨p,o⟩) ∈ positions (runs t) →
      ∀ l ∈ p, (o.reads → ReadOnly ℓ d l) ∧ (o.writes → Own ℓ t l) := by
    intro t i k j p o hp l hl
    obtain ⟨r,st,hr,hst,he,_⟩ := positions_pair hp hp
    exact (each t).2.1 r (List.mem_of_getElem? hr) st (List.mem_of_getElem? hst) p o
      (List.mem_of_getElem? he) l hl
  refine ⟨⟨fun t r hr => hu t r ((hpre t).subset hr),ev,?_,?_,apart,fun _ _ _ => Own.unique hc,fun _ _ h => h.apart⟩,
    fun t => (each t).1,?_⟩
  · exact fun t i k j p o hp hh l hl => (fp t i k j p o hp l hl).1 hh
  · exact fun t i k j p o hp hh l hl => (fp t i k j p o hp l hl).2 hh
  · rintro ⟨t,z,g,hne,stuck⟩
    obtain ⟨r,u,hv⟩ := ((each t).2.2 z g).resolve_left hne
    exact stuck r u hv

/-- SealKV's narrow merge combines the split decoder's partial attention
outputs, with one warp per query row and eight warps per CTA. The B300
launch contract supplies the piece table, initialized workspace, legal
integer ranges, and disjoint output and input buffers. For every such
launch, all admitted prefixes are safe and bounded, and a complete
admitted execution exists. -/
theorem merge :
    ∃ d, decodeKernelText text = .ok d ∧ ∀ ℓ sh, Contract ℓ d sh →
      (ℓ.prog d).Safe ∧ Realizable (ℓ.prog d) := by
  have decoded (r : Except String KDecoded) (h : r.toOption.any (fun d => d.warned.unfused == 34) = true) :
      ∃ d, r = .ok d := by
    cases r with
    | error => cases h
    | ok d => exact ⟨d,rfl⟩
  obtain ⟨d,hdec⟩ := decoded _ decodes
  have hd := Decoded.of hdec
  refine ⟨d,hdec,fun ℓ sh hc => ?_⟩
  have hs := safe hdec hc
  refine ⟨hs,?_⟩
  have counts : Exist.Counts (ℓ.prog d) := by
    intro t u j g b x w _ h
    exact (Bool.false_ne_true (hd.calm _ (List.mem_of_getElem? h))).elim
  exact Exist.realizable_of_safe (Exist.fit_of_decoded hdec hc.cluster hd.peers counts
    (fun _ _ _ _ _ h => (Bool.false_ne_true (hd.calm _ h)).elim)
    (by simp [Realizable.Elements,hc.maps])
    ⟨fun _ _ _ _ h => (Bool.false_ne_true (hd.calm _ h)).elim,
      fun _ _ _ _ _ _ hv _ hu => by rw [(valid_calm hd.calm hv).1] at hu; cases hu⟩) hs

#print axioms merge
#print axioms non_split_preserved

end Lachesis.SealKV
