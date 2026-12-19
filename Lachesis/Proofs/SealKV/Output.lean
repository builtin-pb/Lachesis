import Proofs.SealKV.EpilogueTrace
import Proofs.Kit.Value.Observe

/-! From the lane's two packed stores to the launch's observed output bytes. -/

namespace Lachesis.SealKV

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {sh : Shape}
  {runs : Thread ℓ → List (StepOut Loc)} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}

private theorem final_half (hdec : decodeKernelText text = .ok d) (hc : Contract ℓ d sh)
    (hR : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).Executes runs X) (had : X.Admitted)
    {t : Thread ℓ} (x : Tape (env ℓ d t) (runs t)) (hex : Exited (env ℓ d t) (x.st (runs t).length))
    {k : Nat} {r : StepOut Loc} {fp : List Loc} {z : Nat}
    (hget : (runs t)[k]? = some r) (hr : r = ⟨[[.acc ⟨fp,.write .weak z⟩]],[]⟩) (half : Fin 2) :
    ∃ off ls w, let last := fun ev l => l ∈ ls ∧ X.Writes ev ∧ X.In ev l ∧
        ∀ other, X.Writes other → X.In other l → ¬ X.co ev other
      (off = 0 ∧ (x.st k).pc = 227 ∨ off = 4 ∧ (x.st k).pc = 231) ∧
      (List.range 2).mapM (fun j => ℓ.allocLoc 1 (output ℓ+8*linear t+off+2*half.val+j)) = some ls ∧
      w = bits z (16*half.val) 16 ∧ w < 2^16 ∧
      (∃ ev, ¬X.IsInit ev ∧ ∀ l ∈ ls, last ev l) ∧
      ∀ o, X.Returns last ls (.num o) ↔ o = w := by
  subst r
  have hd := Decoded.of hdec
  let r := StepOut.mk [[Ev.acc ⟨fp,.write .weak z⟩]] []
  have hk := (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨off,hpc,hrow,hlen,hfp⟩ := store_layout hdec hd hc hR.later hx had (t := t)
    (fun _ h => List.mem_of_mem_take h) (x.prior hk.le).later (x.step hget)
    (List.mem_singleton_self _ : [Ev.acc ⟨fp,.write .weak z⟩] ∈ r.own)
    (List.mem_singleton_self _) rfl
  let base := output ℓ+8*linear t+off
  have hidx₀ : 2*half.val < fp.length := by have := half.isLt; omega
  have hidx₁ : 2*half.val+1 < fp.length := by have := half.isLt; omega
  let l₀ := fp[2*half.val]
  let l₁ := fp[2*half.val+1]
  let ls := [l₀,l₁]
  let w := bits z (16*half.val) 16
  have hls : ∀ l ∈ ls, l ∈ fp := by
    intro l hl
    rcases (show l = l₀ ∨ l = l₁ by simpa [ls] using hl) with rfl|rfl
    · exact List.getElem_mem hidx₀
    · exact List.getElem_mem hidx₁
  have hw : w < 2^16 := Nat.mod_lt _ (by decide)
  have hbytes : (List.range 2).mapM (fun j => ℓ.allocLoc 1 (base+2*half.val+j)) = some ls := by
    have h₀ := (hfp (2*half.val) (by omega)).symm.trans (List.getElem?_eq_getElem hidx₀)
    have h₁ := (hfp (2*half.val+1) (by omega)).symm.trans (List.getElem?_eq_getElem hidx₁)
    change ℓ.allocLoc 1 (base+2*half.val) = some l₀ at h₀
    change ℓ.allocLoc 1 (base+2*half.val+1) = some l₁ at h₁
    simp [ls,List.range_succ_eq_map,h₀,h₁]
  refine ⟨off,ls,w,?_,hbytes,rfl,hw,?_⟩
  · rcases hpc with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨b,a⟩
    · exact .inr ⟨b,a⟩
  have ho : ownAt runs t k 0 0 = some (.acc ⟨fp,.write .weak z⟩) := by
    simp [ownAt,hget]
  have hfoot := launch_footprint hdec hc hR hx had
  have hnames := hx
  obtain ⟨name,hinj,hcov,hn,_,_,_,hspace,_⟩ := hnames
  obtain ⟨ev,hevName⟩ := hcov (.own t k 0 0) (by simp [Prog.evAt,ho])
  have hev := Prog.ev_own hn hevName ho
  have hW : X.Writes ev := by simp [Exec.Writes,Exec.acc?,hev,Op.writes]
  have hI : ¬ X.IsInit ev := by simp [Exec.IsInit,hev]
  have hfp' : X.fp ev = fp := by simp [Exec.fp,hev,Ev.fp]
  have hval : X.wv ev = .num z := by simp [Exec.wv,Exec.acc?,hev]
  have hp : (x.st k).pc = 227 ∨ (x.st k).pc = 231 := hpc.elim (fun a => .inl a.1) (fun b => .inr b.1)
  have htime := store_index hdec hex hk hp
  have hown (l : Loc) (hl : l ∈ fp) : Own ℓ t l :=
    (hfoot t r (List.mem_of_getElem? hget) _ (List.mem_singleton_self _) fp (.write .weak z)
      (List.mem_singleton_self _) l hl).2 rfl
  have huniq (other : E) (l : Loc) (hl : l ∈ fp) (hw' : X.Writes other)
      (hin : X.In other l) (hni : ¬ X.IsInit other) : other = ev := by
    rcases Prog.event_cases hn (no_unit_of (runs_units hd.calm hR.later)) other with ⟨l',_,he'⟩ | ⟨u,j,j₁,j₂,y,hy,hnm,he'⟩
    · exact (hni ⟨_,_,he'⟩).elim
    cases y with
    | acc a =>
      obtain ⟨fp',o⟩ := a
      have hwo : o.writes := by simpa [Exec.Writes,Exec.acc?,he'] using hw'
      have hlf : l ∈ fp' := by simpa [Exec.In,Exec.fp,he',Ev.fp] using hin
      obtain ⟨r',st',hr',hst',hevent,_⟩ := positions_pair hy hy
      have ho' := (hfoot u r' (List.mem_of_getElem? hr') st' (List.mem_of_getElem? hst')
        fp' o (List.mem_of_getElem? hevent) l hlf).2 hwo
      have hut : u = t := Own.unique hc ho' (hown l hl)
      subst u
      have hj := (List.getElem?_eq_some_iff.mp hr').1
      obtain ⟨off',hp',_,hlen',hfp''⟩ := store_layout hdec hd hc hR.later hx had (t := t)
        (fun _ h => List.mem_of_mem_take h) (x.prior hj.le).later (x.step hr')
        (List.mem_of_getElem? hst') (List.mem_of_getElem? hevent) hwo
      obtain ⟨a',hla⟩ := List.mem_iff_getElem?.mp hl
      obtain ⟨b',hlb⟩ := List.mem_iff_getElem?.mp hlf
      have ha4 : a' < 4 := hlen ▸ (List.getElem?_eq_some_iff.mp hla).1
      have hb4 : b' < 4 := hlen' ▸ (List.getElem?_eq_some_iff.mp hlb).1
      have haddr := KLaunch.allocLoc_inj ((hfp a' ha4).symm.trans hla) ((hfp'' b' hb4).symm.trans hlb)
      have hsame : (x.st j).pc = (x.st k).pc := by rcases hpc with h|h <;> rcases hp' with h'|h' <;> omega
      have ht := store_index hdec hex hj (hsame.symm ▸ hp)
      rw [hsame] at ht
      have hjk : j = k := by omega
      subst j
      rw [hget] at hr'
      have hre : r' = r := (Option.some.inj hr').symm
      subst r'
      have hj₁ : j₁ = 0 := by
        have h := (List.getElem?_eq_some_iff.mp hst').1
        change j₁ < 1 at h
        omega
      subst j₁
      have hst : st' = [Ev.acc ⟨fp,.write .weak z⟩] := (Option.some.inj hst').symm
      subst st'
      have hj₂ : j₂ = 0 := by
        have h := (List.getElem?_eq_some_iff.mp hevent).1
        change j₂ < 1 at h
        omega
      subst j₂
      exact hinj (hnm.trans hevName.symm)
    | _ => simp [Exec.Writes,Exec.acc?,he'] at hw'
  let src := fun e l => l ∈ ls ∧ X.Writes e ∧ X.In e l ∧ ∀ other, X.Writes other → X.In other l → ¬ X.co e other
  have hsrc (e : E) (l : Loc) : src e l ↔ e = ev ∧ l ∈ ls := by
    constructor
    · rintro ⟨hl,hw',hin',hlast⟩
      have hlev : X.In ev l := by rw [Exec.In,hfp']; exact hls l hl
      refine ⟨?_,hl⟩
      by_cases hi' : X.IsInit e
      · have hne : e ≠ ev := fun h => hI (h ▸ hi')
        exact (hlast ev hW hlev (had.wf.co_init e ev hi' hW ⟨l,hin',hlev⟩ hne)).elim
      · exact huniq e l (hls l hl) hw' hin' hi'
    · rintro ⟨he,hl⟩
      subst e
      have hlev : X.In ev l := by rw [Exec.In,hfp']; exact hls l hl
      refine ⟨hl,hW,hlev,?_⟩
      intro other hw' hi' hco
      by_cases hinit : X.IsInit other
      · have hne : other ≠ ev := fun h => hI (h ▸ hinit)
        have hc' := had.wf.co_init other ev hinit hW ⟨l,hi',hlev⟩ hne
        exact had.wf.co_irrefl ev (had.wf.co_trans ev other ev hco hc' ⟨l,hlev,hlev⟩)
      · have heq := huniq other l (hls l hl) hw' hi' hinit
        exact had.wf.co_irrefl ev (heq ▸ hco)
  have h8 : ∀ l ∈ ls, (X.space l).bits = 8 := by
    intro l hl
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (hls l hl)
    have hj' : j < 4 := hlen ▸ (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte ((hfp j hj').symm.trans hj)
    rw [hspace]
    rfl
  have observed := Exec.returns_slice hsrc hval (by simpa [ls] using hw) h8 (by
    intro j l hj
    have hj₂ : j < 2 := by simpa [ls] using (List.getElem?_eq_some_iff.mp hj).1
    let n := 2*half.val+j
    have hn : n < fp.length := by dsimp [n]; have := half.isLt; omega
    have hval' : fp[n]? = some l := by
      dsimp only [n]
      interval_cases j <;> simpa [ls,l₀,l₁,List.getElem?_eq_getElem,hidx₀,hidx₁] using hj
    rw [hfp']
    refine ⟨⟨n,hval'⟩,?_⟩
    intro b hb
    have hb' : b < 4 := hlen ▸ (List.getElem?_eq_some_iff.mp hb).1
    have hn' : n < 4 := hlen ▸ hn
    have haddr := KLaunch.allocLoc_inj ((hfp b hb').symm.trans hb) ((hfp n hn').symm.trans hval')
    have hbn : b = n := by omega
    subst b
    dsimp only [n,w]
    fin_cases half <;> interval_cases j <;> simp [Val.part,bits] <;> omega)
  exact ⟨⟨ev,hI,fun l hl => (hsrc ev l).mpr ⟨rfl,hl⟩⟩,
    fun o => ⟨observed.2 o,fun ho => ho.symm ▸ observed.1⟩⟩

/-- All complete admitted runs store a finite BF16 merge with the stated
error bound on each live split row. The bound is relative to the
stored f32 partials. -/
theorem merge_numeric (hdec : decodeKernelText text = .ok d) (hc : Contract ℓ d sh) :
    NumericClaim ℓ d := by
  intro runs hcomplete hR E X hx had r hr e he M hv
  have hc' : r/8 < ℓ.nctas := by
    have := hr.1
    simp only [KLaunch.nctas,hc.grid,PTX.vol,Nat.mul_one]
    omega
  have ht' : 32*(r%8)+e/4 < ℓ.nthreads := by
    simp only [KLaunch.nthreads,hc.block,PTX.vol,Nat.mul_one]
    omega
  let t : Thread ℓ := (⟨r/8,hc'⟩,⟨32*(r%8)+e/4,ht'⟩)
  let col : Fin 4 := ⟨e%4,by omega⟩
  have hrow : row t = r := by unfold row linear t; dsimp; omega
  have hcol : 4*lane t + col.val = e := by unfold lane t col; dsimp; omega
  have hd := Decoded.of hdec
  obtain ⟨x,hexit⟩ := exited_tape hd hR hcomplete t
  have H : Replay x sh :=
    ⟨hdec,hc,hrow.symm ▸ hr,launch_reads hdec hc hR hx had t,hexit⟩
  have hnumeric : NumericInputs ℓ (row t) (4*lane t+col.val) M := by rw [hrow,hcol]; exact hv
  obtain ⟨i,q,hi,hpc,hq,hprefix⟩ := loop_finish (e := col) H
  obtain ⟨k,r',fp,z,w,hkpc,hget,hs,_,_,hw,hwf,herr⟩ := epilogue_value H hnumeric hi hpc hq hprefix
  obtain ⟨off,ls,w',hoff,hls,hw',hwsize,hwrite,hrw⟩ :=
    final_half hdec hc hR hx had x hexit hget hs ⟨col.val%2,by omega⟩
  have heq : w = w' := hw.trans hw'.symm
  rw [← heq] at hwsize hrw
  change (x.st k).pc = 227+4*(col.val/2) at hkpc
  have hoff' : off = 4*(col.val/2) := by rcases hoff with ⟨_,_⟩|⟨_,_⟩ <;> omega
  have hgeo := row_lane t
  have haddr (j : Nat) : output ℓ+8*linear t+off+2*(col.val%2)+j = outAddr ℓ r+2*e+j := by
    unfold outAddr
    omega
  refine ⟨ls,w,?_,hwsize,hwrite,hrw,hwf,?_⟩
  · simpa only [haddr] using hls
  · change |((Float.bf16.ex false w).toRat : ℝ) - exactMerge ℓ r e| ≤ _
    simpa only [hrow,hcol,countFor] using herr

#print axioms merge_numeric

end Lachesis.SealKV
