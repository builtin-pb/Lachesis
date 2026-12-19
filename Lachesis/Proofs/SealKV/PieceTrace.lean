import Proofs.SealKV.Thread
import Proofs.SealKV.Numeric
import Proofs.Kit.Value.Registers

/-!
The four unrolled bodies and the scalar tail have one arithmetic
dependence graph. Check it on the decoded instructions. Retain the
maximum and the input load as snapshots of the actual run.
-/

namespace Lachesis.SealKV

open Front Flow Origin
open Lachesis.Float (f32)

def accumReg (e : Fin 4) : Nat := [56,55,54,53][e.val]

private def lseReg (site : Fin 5) : Nat := [69,91,112,134,163][site.val]
private def maxReg (site : Fin 5) : Nat := [71,93,114,136,165][site.val]
private def valueReg (site : Fin 5) (e : Fin 4) : Nat := [78,100,121,143,172][site.val]+e.val

private def core (d : KDecoded) (site : Fin 5) : List Flow.Line :=
  (d.body.drop ((piecePC site).2-18)).take 18

private def scalar (op : Float.Arith) : AluOp := .flt op f32 1 .rn false false
private def maximum : AluOp := scalar (.pick true false 2)
private def entry (d : Nat) : Origin := .source 0 (.reg d)
private def center (site : Fin 5) : Origin := .source 1 (.reg (maxReg site))
private def factor (site : Fin 5) (d : Nat) : Origin :=
  .approx .ex2 false [.alu (scalar .sub) [entry d,center site]]

private def weight (site : Fin 5) : Origin := factor site (lseReg site)
private def rescale (site : Fin 5) : Origin := factor site 50
private def accumulator (site : Fin 5) (e : Fin 4) : Origin :=
  .alu (scalar .fma) [entry (accumReg e),rescale site,
    .alu (scalar .mul) [weight site,.source 8 (.reg (valueReg site e))]]
private def denominator (site : Fin 5) : Origin :=
  .alu (scalar .fma) [entry 51,rescale site,weight site]
private def saveCenter (site : Fin 5) : Origin := .alu .mov [center site]

private def cut (i : Nat) : Bool := i == 0
private def checks (d : KDecoded) (site : Fin 5) : Bool :=
  let code := core d site
  let b := scan cut code
  computes code (tables cut code) 0 maximum [entry 50,entry (lseReg site)] &&
  result code 0 == center site &&
  decide (code.length = 18) &&
  read b 0 (.reg 50) == saveCenter site &&
  read b 0 (.reg 51) == denominator site &&
  (List.finRange 4).all fun e => read b 0 (.reg (accumReg e)) == accumulator site e

private theorem checked :
    (decodeKernelText text).toOption.any (fun d => (List.finRange 5).all (checks d)) = true := by
  native_decide

variable {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {rs : List (StepOut Loc)}
  {x : Tape (env ℓ d t) rs} {i : Nat} {site : Fin 5}

private theorem checked_at (hdec : decodeKernelText text = .ok d) :
    checks d site = true := by
  have h := checked
  rw [hdec] at h
  exact List.all_eq_true.mp (show (List.finRange 5).all (checks d) = true from h) _ (by simp)

/-- If the tape follows the arithmetic body, the end registers carry the
specified operations on its entry registers and its actual load results. -/
theorem piece_origins (hdec : decodeKernelText text = .ok d)
    (hi : i+18 ≤ rs.length) (hf : (x.st (i+18)).fault = false)
    (hpc : ∀ k < 18, (x.st (i+k)).pc = (piecePC site).2-18+k) :
    (∃ n, (∀ m, Gives x i (center site) m ↔ m = n) ∧
      Gives x i (.alu maximum [entry 50,entry (lseReg site)]) n) ∧
    (∀ n, (x.st (i+18)).regs 50 = some n → Gives x i (saveCenter site) n) ∧
    (∀ n, (x.st (i+18)).regs 51 = some n → Gives x i (denominator site) n) ∧
    ∀ (e : Fin 4) n, (x.st (i+18)).regs (accumReg e) = some n → Gives x i (accumulator site e) n := by
  have hc := checked_at (site := site) hdec
  simp only [checks,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hmax,hm⟩,hlen⟩,hmout⟩,hden⟩,hacc⟩ := hc
  have hseg : Origin.Segment x i (core d site) := by
    constructor
    · rw [hlen]; exact ⟨hi,hf⟩
    · intro k z hz
      have hk : k < 18 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hz).1
      rw [hpc k hk]
      change d.body[(piecePC site).2-18+k]? = some z
      simpa only [core,List.getElem?_take_of_lt hk,List.getElem?_drop] using hz
  have hs := hseg.sound cut
  rw [hlen] at hs
  refine ⟨?_,fun n hn => hmout ▸ hs hn,fun n hn => hden ▸ hs hn,?_⟩
  · simpa only [hm] using hseg.result hmax
  · intro e n hn
    exact (beq_iff_eq.mp (List.all_eq_true.mp hacc e (by simp))) ▸ hs hn

private theorem origin_weight {a m d n : Nat}
    (h : Gives x i (factor site d) n)
    (ha : (x.st i).regs d = some a) (hm : (x.st (i+1)).regs (maxReg site) = some m) :
    ∃ z, (scalar .sub).gives [a,m] z ∧ Float.Holds .ex2 false [z] n := by
  obtain ⟨_,hv,he⟩ := gives_approx.mp h
  obtain ⟨z,_,hsub,hvs,rfl⟩ := List.forall₂_cons_left_iff.mp hv
  cases hvs
  obtain ⟨a',m',ha',hm',hh⟩ := hsub.binary
  have ea : a' = a := Option.some.inj ((gives_source.mp ha').symm.trans (by simpa [TState.val] using ha))
  have em : m' = m := Option.some.inj ((gives_source.mp hm').symm.trans (by simpa [TState.val] using hm))
  exact ⟨z,by simpa only [ea,em] using hh,he⟩

private theorem init_word {d n w : Nat} (h : Gives x i (entry d) n)
    (hw : (x.st i).regs d = some w) : n = w :=
  Option.some.inj ((gives_source.mp h).symm.trans (by simpa [TState.val] using hw))

/-- The model's arithmetic relations on the words before and after one
unmasked piece. The value register is the corresponding element of the
vector load in the body. -/
theorem piece_arithmetic (hdec : decodeKernelText text = .ok d)
    (hi : i+18 ≤ rs.length) (hf : (x.st (i+18)).fault = false)
    (hpc : ∀ k < 18, (x.st (i+k)).pc = (piecePC site).2-18+k)
    (e : Fin 4) {m l a y v m' l' a' : Nat}
    (hm : (x.st i).regs 50 = some m)
    (hl : (x.st i).regs 51 = some l)
    (ha : (x.st i).regs (accumReg e) = some a)
    (hy : (x.st i).regs (lseReg site) = some y)
    (hv : (x.st (i+8)).regs (valueReg site e) = some v)
    (hm' : (x.st (i+18)).regs 50 = some m')
    (hl' : (x.st (i+18)).regs 51 = some l')
    (ha' : (x.st (i+18)).regs (accumReg e) = some a') :
    maximum.gives [m,y] m' ∧
      (∃ sc wt s w, (scalar .sub).gives [m,m'] s ∧ Float.Holds .ex2 false [s] sc ∧
        (scalar .sub).gives [y,m'] w ∧ Float.Holds .ex2 false [w] wt ∧
        (scalar .fma).gives [l,sc,wt] l') ∧
      (∃ sc wt s w p, (scalar .sub).gives [m,m'] s ∧ Float.Holds .ex2 false [s] sc ∧
        (scalar .sub).gives [y,m'] w ∧ Float.Holds .ex2 false [w] wt ∧
        (scalar .mul).gives [wt,v] p ∧ (scalar .fma).gives [a,sc,p] a') := by
  obtain ⟨hcenter,hmout,hden,hacc⟩ := piece_origins hdec hi hf hpc
  obtain ⟨w,hw,hg⟩ := hcenter
  obtain ⟨q,hq,hcopy⟩ := (hmout _ hm').unary
  have hq' := hw _ |>.mp hq
  have hmcopy : m' = q := determined rfl hcopy
  subst q w
  have hreg : (x.st (i+1)).regs (maxReg site) = some m' := by
    simpa [center,TState.val] using gives_source.mp hq
  obtain ⟨x,y',hx,hy',hmax⟩ := hg.binary
  rw [init_word hx hm,init_word hy' hy] at hmax
  refine ⟨hmax,?_,?_⟩
  · obtain ⟨l₀,sc,wt,hl₀,hsc,hwt,hfma⟩ := (hden _ hl').ternary
    obtain ⟨s,hs,he⟩ := origin_weight hsc hm hreg
    obtain ⟨w,hw',he'⟩ := origin_weight hwt hy hreg
    exact ⟨sc,wt,s,w,hs,he,hw',he',by simpa only [init_word hl₀ hl] using hfma⟩
  · obtain ⟨a₀,sc,p,ha₀,hsc,hp,hfma⟩ := (hacc e _ ha').ternary
    obtain ⟨wt,v₀,hwt,hv₀,hmul⟩ := hp.binary
    have hvw : v₀ = v := Option.some.inj ((gives_source.mp hv₀).symm.trans (by simpa [TState.val] using hv))
    obtain ⟨s,hs,he⟩ := origin_weight hsc hm hreg
    obtain ⟨w,hw',he'⟩ := origin_weight hwt hy hreg
    exact ⟨sc,wt,s,w,p,hs,he,hw',he',by simpa only [hvw] using hmul,
      by simpa only [init_word ha₀ ha] using hfma⟩

private theorem fold_reg {xs : List (Nat × Val × Nat)} {s : State} {d n : Nat}
    (hd : (xs.map Prod.fst).Nodup) (hm : ∃ v, (d,v,n) ∈ xs) :
    (xs.foldl (fun t (d,_,n) => t.set d n) s).regs d = some n := by
  induction xs generalizing s with
  | nil => simp at hm
  | cons a xs ih =>
    obtain ⟨v,hv⟩ := hm
    rcases List.mem_cons.mp hv with rfl | ht
    · have hnot : d ∉ xs.map Prod.fst := (List.nodup_cons.mp hd).1
      rw [List.foldl_cons,Warp.foldl_set_regs Prod.fst (fun x : Nat × Val × Nat => x.2.2) hnot
        (fun z hz => List.mem_map_of_mem hz)]
      simp [TState.set]
    · exact ih (List.nodup_cons.mp hd).2 ⟨v,ht⟩

private theorem reads_word (hd : Decoded d) {sh : Shape} (hc : Contract ℓ d sh)
    {s : State} {r : StepOut Loc} {z : State} {ds : List Nat} {a : Src Nat} {addr j reg : Nat}
    (hline : (env ℓ d t).code[s.pc]? = some (none,.ldNc 4 ds a))
    (hv : Valid (env ℓ d t) s r z) (hr : Reads ℓ d r)
    (ha : s.val (env ℓ d t) a = some addr) (hal : addr % (4*ds.length) = 0)
    (hbuf : ℓ.Buffer addr (4*ds.length)) (hdest : ds[j]? = some reg) (hnd : ds.Nodup)
    (hw : Word ℓ (addr+4*j)) (hsep : Apart (output ℓ) (256*rows ℓ) (addr+4*j) 4) :
    z.regs reg = some (ℓ.word (addr+4*j)) := by
  have hj := (List.getElem?_eq_some_iff.mp hdest).1
  obtain ⟨fps,he,hfoot⟩ := elems_buffer (c := t.1.val) (t := t.2.val) hc.admits hd.globals
    (Nat.mul_pos (by decide) (by omega)) hbuf hal
  obtain ⟨fps',cs,he',hcs,hloaded,rfl,rfl⟩ := valid_ldNc hline hv
  rw [TState.num_of_val ha] at he'
  change (ℓ.env d t.1 t.2).elems (.sp .global) 4 ds.length addr = _ at he'
  rw [he] at he'
  cases he'
  obtain ⟨fp,hfp,hlen,haddr⟩ := hfoot j hj
  have hjc : j < cs.length := by omega
  let c := cs[j]
  have hcz : cs[j]? = some c := List.getElem?_eq_getElem hjc
  have hval : c.2 = ℓ.word (addr+4*j) := by
    have hem : Ev.acc ⟨fp,.nc c.1⟩ ∈ (fps.zip cs).map (fun (fp,v,_) => .acc ⟨fp,.nc v⟩) :=
      List.mem_map.mpr ⟨(fp,c),List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hfp,hcz⟩),rfl⟩
    have hno : ∀ l ∈ fp, ¬OutputByte ℓ l := by
      intro l hh
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hh
      have hi' := (List.getElem?_eq_some_iff.mp hi).1
      rw [hlen] at hi'
      have ha' : ℓ.allocLoc 1 (addr+4*j+i) = some l := by
        simpa only [Nat.mul_comm 4 j] using haddr i l hi
      exact (readOnly_written hc ⟨by omega,by omega⟩ hw.written ha' hsep).2
    have hs := hr.input _ (by simp) fp c.1 hem (addr+4*j) c.2 (ℓ.word (addr+4*j))
      (by simpa only [hlen] using hloaded c (List.getElem_mem hjc))
      (by omega) (by simpa only [Nat.mul_comm 4 j] using haddr) hno (by simpa only [hlen] using hw.holds)
    rw [hlen,show 256^4 = 2^32 by decide,Nat.mod_eq_of_lt hw.width] at hs
    exact hs
  change ((ds.zip cs).foldl (fun t (d,_,n) => t.set d n) s).regs reg = _
  rw [← hval]
  refine fold_reg ?_ ⟨c.1,?_⟩
  · simpa only [List.map_fst_zip (Nat.le_of_eq hcs.symm)] using hnd
  · exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hdest,hcz⟩)

private def pieceRoute (site : Fin 5) (masked : Bool) : List Nat :=
  let (first,last) := piecePC site
  List.range' first ((if masked then last-18 else last)-first)

private def logSrc (site : Fin 5) : Src Nat := .disp [68,90,111,133,162][site.val] 64 0
private def opSrc (site : Fin 5) : Src Nat := .disp [77,99,120,142,171][site.val] 64 0

private def routeChecks (d : KDecoded) (site : Fin 5) : Bool :=
  let (first,last) := piecePC site
  (d.body[last-21]? == some (none,.ldNc 4 [lseReg site] (logSrc site))) &&
  (d.body[last-11]? == some (none,.ldNc 4 ((List.finRange 4).map (valueReg site)) (opSrc site))) &&
  ([false,true].all fun masked =>
    Path.counters d.body (simplify (pieceTests masked)) last 29 first (bank (headerRegs (site == 4)))
      (pieceAccesses site masked) == some (pieceRoute site masked))

private theorem routes_checked :
    (decodeKernelText text).toOption.any (fun d => (List.finRange 5).all (routeChecks d)) = true := by native_decide

private theorem routes_at (hdec : decodeKernelText text = .ok d) : routeChecks d site = true := by
  have h := routes_checked
  rw [hdec] at h
  exact List.all_eq_true.mp (show (List.finRange 5).all (routeChecks d) = true from h) _ (by simp)

/-- Follow the checked main-loop or tail body on a complete tape. It
reaches the next cut even when the LSE marks the piece fully masked. -/
theorem piece_route (hdec : decodeKernelText text = .ok d) {sh : Shape} (hc : Contract ℓ d sh)
    (hs : splitRow ℓ (row t)) {p : Nat} (hp : p+pieceOffset site < countFor t)
    (hpc : (x.st i).pc = (piecePC site).1) (hff : (x.st i).fault = false)
    (hb : Holds (vals t p (site == 4) (pieceOffset site)) (bank (headerRegs (site == 4))) (x.st i))
    (hread : ∀ r ∈ rs, Reads ℓ d r) (hi : i ≤ rs.length) (hexit : Exited (env ℓ d t) (x.st rs.length)) :
    let ρ := vals t p (site == 4) (pieceOffset site)
    let masked := decide (ℓ.word (lseAddr ℓ (row t) (p+pieceOffset site)) = maskedWord)
    let pcs := pieceRoute site masked
    i+pcs.length ≤ rs.length ∧ (x.st (i+pcs.length)).pc = (piecePC site).2 ∧
      (x.st (i+pcs.length)).fault = false ∧ Holds ρ (bank (headerRegs (site == 4))) (x.st (i+pcs.length)) ∧
      (∀ k pc, pcs[k]? = some pc → (x.st (i+k)).pc = pc ∧
        ∀ k' ds a, (env ℓ d t).code[pc]? = some (none,.ldNc k' ds a) →
          ∃ addr vs, .input addr vs ∈ pieceAccesses site masked ∧ ds.length = vs.length ∧
            (x.st (i+k)).val (env ℓ d t) a = some (addr.eval ρ)) := by
  let ρ := vals t p (site == 4) (pieceOffset site)
  let masked := decide (ℓ.word (lseAddr ℓ (row t) (p+pieceOffset site)) = maskedWord)
  have hd := Decoded.of hdec
  have hroute := routes_at (site := site) hdec
  simp only [routeChecks,Bool.and_eq_true,beq_iff_eq] at hroute
  have hr := beq_iff_eq.mp (List.all_eq_true.mp hroute.2 masked (by cases masked <;> decide))
  obtain ⟨hcorrect,haccess⟩ := piece_conditions hd hc t hs site p hp
  have hwin : (env ℓ d t).window = 0 := by
    have h1 : d.cluster = (1, 1, 1) := hd.cluster
    simp [env,KLaunch.prog,KLaunch.env,threadEnv,KLaunch.clusters,h1]
  have hpcheck := hd.piece site masked
  unfold pieceCheck at hpcheck
  obtain ⟨hlen,hpcs,b,hcut,hf,hend⟩ := Path.follow x (by rwa [hpc]) (by rwa [hpc]) hwin hd.lineOK
    hcorrect.sound hb hff footprint_empty haccess hread hi hexit
    (cut := arrives (piecePC site).2 (headerRegs (site == 4))) (pcs := pieceRoute site masked)
  obtain ⟨hendpc,hendbank⟩ := arrival_same (j' := pieceOffset site) hcut hend
  exact ⟨hlen,hendpc,hf,hendbank,hpcs⟩

theorem keeps_reg {u k r : Nat} (hlive : x.Live (u+k))
    (hcode : ∀ j < k, ∃ z, (env ℓ d t).code[(x.st (u+j)).pc]? = some z ∧ r ∉ Warp.writesOf z.2) :
    (x.st (u+k)).regs r = (x.st u).regs r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨z,hz,hn⟩ := hcode k (Nat.lt_succ_self _)
    have hk : u+k < rs.length := by have := hlive.1; omega
    obtain ⟨_,g,op,ho,hstep⟩ := Warp.stepFacts (x.step (List.getElem?_eq_getElem hk))
    cases Option.some.inj (ho.symm.trans hz)
    exact (hstep.regs hlive.2 r hn).trans
      (ih (hlive.earlier (by omega)) (fun j hj => hcode j (Nat.lt_succ_of_lt hj)))

private def unchanged (d : KDecoded) (site : Fin 5) : Bool :=
  let pcs := pieceRoute site true
  pcs.all fun pc => (d.body[pc]?).any fun z =>
    [50,51,53,54,55,56].all fun r => !((Warp.writesOf z.2).contains r)

private theorem frames_checked :
    (decodeKernelText text).toOption.any (fun d => (List.finRange 5).all (unchanged d)) = true := by
  native_decide

private theorem frame_at (hdec : decodeKernelText text = .ok d) :
    ∀ j (hj : j < (pieceRoute site true).length), ∀ r ∈ [50,51,53,54,55,56],
      ∃ z, d.body[(pieceRoute site true)[j]'hj]? = some z ∧ r ∉ Warp.writesOf z.2 := by
  have h := frames_checked
  rw [hdec] at h
  have hc := List.all_eq_true.mp (show (List.finRange 5).all (unchanged d) = true from h) site (by simp)
  intro j hj r hr
  obtain ⟨z,hz,hn⟩ := (Option.any_eq_true _ _).mp
    (List.all_eq_true.mp hc _ (List.getElem_mem hj))
  have hh := List.all_eq_true.mp hn r hr
  exact ⟨z,hz,by simpa using hh⟩

private theorem route_alignment (site : Fin 5) :
    let (first,last) := piecePC site
    first + 3 ≤ last - 18 ∧ (pieceRoute site true).length = last-18-first ∧
      (pieceRoute site false).length = (pieceRoute site true).length+18 := by
  fin_cases site <;> decide

private theorem route_get (site : Fin 5) (masked : Bool) {j : Nat} (hj : j < (pieceRoute site masked).length) :
    (pieceRoute site masked)[j]? = some ((piecePC site).1+j) := by
  rw [List.getElem?_eq_getElem hj]
  simp [pieceRoute,List.getElem_range']

private theorem keeps_before_core (hdec : decodeKernelText text = .ok d) {masked : Bool}
    (atPC : ∀ j pc, (pieceRoute site masked)[j]? = some pc → (x.st (i+j)).pc = pc)
    (hend : x.Live (i+(pieceRoute site true).length)) {r : Nat} (hr : r ∈ [50,51,53,54,55,56]) :
    (x.st (i+(pieceRoute site true).length)).regs r = (x.st i).regs r := by
  apply keeps_reg hend
  intro j hj
  obtain ⟨z,hz,hn⟩ := frame_at hdec j hj r hr
  have hj' : j < (pieceRoute site masked).length := by
    cases masked
    · rw [(route_alignment site).2.2]; omega
    · exact hj
  have hs := atPC _ _ (route_get site masked hj')
  have hpos := route_get site true hj
  rw [List.getElem?_eq_getElem hj] at hpos
  rw [Option.some.inj hpos] at hz
  exact ⟨z,by rw [hs]; exact hz,hn⟩

private theorem log_frame (hdec : decodeKernelText text = .ok d) :
    ∀ j < 2, ∃ z, d.body[(piecePC site).2-20+j]? = some z ∧ lseReg site ∉ Warp.writesOf z.2 := by
  have h : (decodeKernelText text).toOption.any (fun d =>
      (List.finRange 5).all fun site => (List.finRange 2).all fun j =>
        (d.body[(piecePC site).2-20+j.val]?).any
          (fun z => !(Warp.writesOf z.2).contains (lseReg site))) = true := by native_decide
  rw [hdec] at h
  change (List.finRange 5).all _ = true at h
  have ht := List.all_eq_true.mp h site (by simp)
  intro j hj
  have h' := List.all_eq_true.mp ht ⟨j,hj⟩ (by simp)
  obtain ⟨z,hz,hn⟩ := (Option.any_eq_true _ _).mp h'
  exact ⟨z,hz,by simpa using hn⟩

/-- The six registers carried across piece boundaries include the
denominator and maximum common to all four of the lane's columns. -/
def AtWords (e : Fin 4) (s : State) (q : MergeWords) : Prop :=
  s.regs 50 = some q.center ∧ s.regs 51 = some q.mass ∧ s.regs (accumReg e) = some q.sum

theorem words_at_cut {s : State} {ρ : Valuation} {b : Bool}
    (h : Holds ρ (bank (headerRegs b)) s) (e : Fin 4) : ∃ q, AtWords e s q := by
  have hm : (bank (headerRegs b))[50]? = some none := by rw [getElem?_bank]; cases b <;> decide +kernel
  have hl : (bank (headerRegs b))[51]? = some none := by rw [getElem?_bank]; cases b <;> decide +kernel
  have ha : (bank (headerRegs b))[accumReg e]? = some none := by
    rw [getElem?_bank]; cases b <;> fin_cases e <;> decide +kernel
  obtain ⟨m,hm',_⟩ := h hm
  obtain ⟨l,hl',_⟩ := h hl
  obtain ⟨a,ha',_⟩ := h ha
  exact ⟨⟨m,l,a⟩,hm',hl',ha'⟩

private theorem scalar_port {s : State} {a : Src Nat} {ρ : Valuation}
    {site : Fin 5} {masked : Bool}
    (h : ∃ addr vs, .input addr vs ∈ pieceAccesses site masked ∧ 1 = vs.length ∧
          s.val (env ℓ d t) a = some (addr.eval ρ)) :
    s.val (env ℓ d t) a = some ((logLoad site).eval ρ) := by
  obtain ⟨addr,vs,hm,hlen,hval⟩ := h
  simp only [pieceAccesses,List.singleton_append,List.mem_cons] at hm
  rcases hm with he|he
  · cases he; exact hval
  · cases masked
    · simp only [Bool.false_eq_true,ite_false,List.mem_singleton,Access.input.injEq] at he
      obtain ⟨_,rfl⟩ := he
      contradiction
    · simp at he

private theorem vector_port {s : State} {a : Src Nat} {ρ : Valuation}
    {site : Fin 5}
    (h : ∃ addr vs, .input addr vs ∈ pieceAccesses site false ∧ 4 = vs.length ∧
          s.val (env ℓ d t) a = some (addr.eval ρ)) :
    s.val (env ℓ d t) a = some ((valueLoad site).eval ρ) := by
  obtain ⟨addr,vs,hm,hlen,hval⟩ := h
  simp only [pieceAccesses,Bool.false_eq_true,ite_false,List.singleton_append,List.mem_cons,List.not_mem_nil,or_false,
    Access.input.injEq] at hm
  rcases hm with ⟨_,rfl⟩|⟨rfl,_⟩
  · contradiction
  · exact hval

/-- One visit of the scalar tail or unrolled body advances the numerical
prefix for this lane's selected column. The recurrence consumes the
actual LSE and partial value read in this tape. -/
theorem piece_step (hdec : decodeKernelText text = .ok d) {sh : Shape} (hc : Contract ℓ d sh)
    (hs : splitRow ℓ (row t)) {p : Nat} (hp : p+pieceOffset site < countFor t)
    (hpc : (x.st i).pc = (piecePC site).1) (hff : (x.st i).fault = false)
    (hb : Holds (vals t p (site == 4) (pieceOffset site)) (bank (headerRegs (site == 4))) (x.st i))
    (hread : ∀ r ∈ rs, Reads ℓ d r) (hi : i ≤ rs.length) (hexit : Exited (env ℓ d t) (x.st rs.length))
    (e : Fin 4)
    {q : MergeWords} (hq : AtWords e (x.st i) q)
    (hpre : Prefix ℓ (row t) (4*lane t+e.val) (p+pieceOffset site) q) :
    ∃ j q', i < j ∧ j ≤ rs.length ∧ (x.st j).pc = (piecePC site).2 ∧
      (x.st j).fault = false ∧
      Holds (vals t p (site == 4) (pieceOffset site)) (bank (headerRegs (site == 4))) (x.st j) ∧
      AtWords e (x.st j) q' ∧ Prefix ℓ (row t) (4*lane t+e.val) (p+pieceOffset site+1) q' := by
  let b := p + pieceOffset site
  let w := ℓ.word (lseAddr ℓ (row t) b)
  let k := (pieceRoute site true).length
  let ρ := vals t p (site == 4) (pieceOffset site)
  have hgeom := route_alignment site
  have hk : (piecePC site).1+k = (piecePC site).2-18 := by dsimp [k]; omega
  have hk₀ : 3 ≤ k := by omega
  have heReg : accumReg e ∈ [50,51,53,54,55,56] := by fin_cases e <;> decide
  have hroute := piece_route (site := site) hdec hc hs hp hpc hff hb hread hi hexit
  by_cases hmasked : w = maskedWord
  · simp only [show decide (ℓ.word (lseAddr ℓ (row t) (p+pieceOffset site)) = maskedWord) = true
      from decide_eq_true hmasked] at hroute
    obtain ⟨hj,hpc',hf',hb',hp_at⟩ := hroute
    have hkeep (r : Nat) (hr : r ∈ [50,51,53,54,55,56]) :=
      keeps_before_core hdec (masked := true) (fun j pc h => (hp_at j pc h).1) ⟨hj,hf'⟩ (r := r) hr
    refine ⟨i+k,q,by omega,hj,hpc',hf',hb',?_,Prefix.skip hpre hmasked⟩
    exact ⟨(hkeep 50 (by simp)).trans hq.1,
      (hkeep 51 (by simp)).trans hq.2.1,(hkeep _ heReg).trans hq.2.2⟩
  · simp only [show decide (ℓ.word (lseAddr ℓ (row t) (p+pieceOffset site)) = maskedWord) = false
      from decide_eq_false hmasked] at hroute
    obtain ⟨hj,hpc',hf',hb',hp_at⟩ := hroute
    have hlen : (pieceRoute site false).length = k+18 := hgeom.2.2
    let j := i+(k+18)
    rw [hlen] at hj hpc' hf' hb'
    have hlive : x.Live j := ⟨hj,hf'⟩
    have hat (u : Nat) (hu : u < k+18) :=
      hp_at u _ (route_get site false (hlen ▸ hu))
    have hkeep (r : Nat) (hr : r ∈ [50,51,53,54,55,56]) :=
      keeps_before_core hdec (masked := false) (fun u pc g => (hp_at u pc g).1)
        (hlive.earlier (by dsimp [j]; omega : i+k ≤ j)) (r := r) hr
    have hstart : AtWords e (x.st (i+k)) q :=
      ⟨(hkeep 50 (by simp)).trans hq.1,
        (hkeep 51 (by simp)).trans hq.2.1,(hkeep _ heReg).trans hq.2.2⟩
    have hpcCore : ∀ u < 18, (x.st ((i+k)+u)).pc = (piecePC site).2-18+u := by
      intro u hu
      have h' := (hat (k+u) (by omega)).1
      rwa [← Nat.add_assoc,← Nat.add_assoc,hk] at h'
    have hd := Decoded.of hdec
    have ⟨hlog,hop⟩ := (show (d.body[(piecePC site).2-21]? = some (none,.ldNc 4 [lseReg site] (logSrc site)) ∧
        d.body[(piecePC site).2-11]? = some (none,.ldNc 4 ((List.finRange 4).map (valueReg site)) (opSrc site))) from
      by have h := routes_at (site := site) hdec; simp only [routeChecks,Bool.and_eq_true,beq_iff_eq] at h; exact h.1)
    have hap := hc.outputApart
    have hrow := pieceRow_lt hc hs hp
    have hwidthL := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hrow)
    have hwidthO := Nat.mul_le_mul_left 512 (Nat.succ_le_of_lt hrow)
    have hlan : lane t < 32 := Nat.mod_lt _ (by decide)
    have ⟨hAddrL,hAddrO⟩ := piece_addrs hc t p site hs hp
    have hL : (x.st (i+k)).regs (lseReg site) = some w := by
      let u := k-3
      have hu : u < k+18 := by omega
      have hpcL : (piecePC site).1+u = (piecePC site).2-21 := by dsimp [u]; omega
      have hcL : (env ℓ d t).code[(x.st (i+u)).pc]? = some (none,.ldNc 4 [lseReg site] (logSrc site)) := by
        rw [(hat _ hu).1,hpcL]; exact hlog
      have haddr := scalar_port ((hat _ hu).2 4 [lseReg site] (logSrc site) (hpcL.symm ▸ hlog))
      have hvL := (hc.piecesWritten _ hs b hp).1
      have halv : lseAddr ℓ (row t) b % (4*[lseReg site].length) = 0 := by
        have := hc.lseAlignment
        change (lse ℓ + 4 * pieceRow ℓ (row t) b) % 4 = 0
        omega
      have hsp : Apart (output ℓ) (256*rows ℓ) (lseAddr ℓ (row t) b) 4 :=
        subApart hap.2.1 (by unfold lseAddr; omega) (by unfold lseAddr; dsimp [b]; omega)
      have ht : i+u < rs.length := by dsimp [u]; omega
      have hreadL := reads_word hd hc hcL (x.step (List.getElem?_eq_getElem ht))
        (hread _ (List.getElem_mem ht)) (by rw [← hAddrL]; exact haddr) halv
        (KLaunch.Written.buffer hvL.written) (j := 0) rfl (by simp) (by simpa using hvL) (by simpa using hsp)
      have hframe := keeps_reg (u := i+u+1) (k := 2) (r := lseReg site) (x := x)
        (by simpa only [show i+u+1+2 = i+k by dsimp [u]; omega] using hlive.earlier (show i+k ≤ j by dsimp [j]; omega))
        (fun z hz => by
          obtain ⟨l,hl,hn⟩ := log_frame (site := site) hdec z hz
          refine ⟨l,?_,hn⟩
          have hh := (hat (u+1+z) (by dsimp [u]; omega)).1
          rw [show i+u+1+z = i+(u+1+z) by omega,hh,
            show (piecePC site).1+(u+1+z) = (piecePC site).2-20+z by dsimp [u]; omega]
          exact hl)
      rw [show i+u+1+2 = i+k by dsimp [u]; omega] at hframe
      exact hframe.trans (by simpa [w] using hreadL)
    let v := opAddr ℓ (row t) b + 16*lane t
    have hwordIndex : v+4*e.val = opAddr ℓ (row t) b + 4*(4*lane t+e.val) := by dsimp [v]; omega
    have hO : (x.st (i+k+8)).regs (valueReg site e) = some (ℓ.word (opAddr ℓ (row t) b+4*(4*lane t+e.val))) := by
      let ds := (List.finRange 4).map (valueReg site)
      have hds : ds.length = 4 := by simp [ds]
      have hpcO : (piecePC site).1+(k+7) = (piecePC site).2-11 := by omega
      have hline : (env ℓ d t).code[(x.st (i+(k+7))).pc]? = some (none,.ldNc 4 ds (opSrc site)) := by
        rw [(hat _ (by omega)).1,hpcO]; exact hop
      have ha := vector_port ((hat _ (by omega)).2 4 ds (opSrc site) (hpcO.symm ▸ hop))
      have ha' : (x.st (i+(k+7))).val (env ℓ d t) (opSrc site) = some v := by rwa [hAddrO] at ha
      have hA : v % (4*ds.length) = 0 := by
        rw [hds]
        have := hc.opAlignment
        unfold v opAddr
        omega
      have hbuf : ℓ.Buffer v (4*ds.length) := by
        rw [hds]
        exact KLaunch.Buffer.sub hc.opBuffer (by unfold v opAddr; omega)
          (by unfold v opAddr; dsimp [b]; omega)
      have hdest : ds[e.val]? = some (valueReg site e) := by simp [ds,e.isLt]
      have hnd : ds.Nodup := by fin_cases site <;> decide
      have hmem' : Apart (output ℓ) (256*rows ℓ) (v+4*e.val) 4 :=
        subApart hap.1 (by unfold v opAddr; omega)
          (by unfold v opAddr; dsimp [b]; have := e.isLt; omega)
      have hword : Word ℓ (v+4*e.val) :=
        written_word hc.admits (written_sub ((hc.piecesWritten _ hs b hp).2 hmasked)
          (by dsimp [v]; omega) (by dsimp [v]; have := e.isLt; omega))
      have ht : i+(k+7) < rs.length := by omega
      have hvO := reads_word hd hc hline (x.step (List.getElem?_eq_getElem ht))
        (hread _ (List.getElem_mem ht)) ha' hA hbuf hdest hnd hword hmem'
      simpa only [hwordIndex,show i+(k+7)+1 = i+k+8 by omega] using hvO
    obtain ⟨q',hq'⟩ := words_at_cut hb' e
    obtain ⟨hm,⟨sc₁,wt₁,s₁,w₁,hs₁,hsc₁,hw₁,hwt₁,hl⟩,sc₂,wt₂,s₂,w₂,vv,hs₂,hsc₂,hw₂,hwt₂,hvv,ha⟩ :=
      piece_arithmetic (site := site) hdec (by simpa only [Nat.add_assoc] using hj)
        (by simpa only [Nat.add_assoc] using hf') hpcCore e hstart.1 hstart.2.1 hstart.2.2 hL hO
        (by simpa only [Nat.add_assoc] using hq'.1) (by simpa only [Nat.add_assoc] using hq'.2.1)
        (by simpa only [Nat.add_assoc] using hq'.2.2)
    exact ⟨j,q',by dsimp [j]; omega,hj,hpc',hf',hb',hq',
      Prefix.take hpre hmasked hm ⟨s₁,hs₁,hsc₁⟩ ⟨w₁,hw₁,hwt₁⟩ hl
        ⟨s₂,hs₂,hsc₂⟩ ⟨w₂,hw₂,hwt₂⟩ hvv ha⟩

#print axioms piece_arithmetic

end Lachesis.SealKV
