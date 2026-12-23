import Proofs.Snapshot.Fp8Gemm.Result.Scales

/-! # The output's bytes

In a finished visit each of 32 lanes ships each strip with one copy. A byte that a lane stored in the strip goes to its
element of the output by every one of these copies, since each reads it from that store: earlier visits' stores of the byte
come before the store, later ones after the copy. No other write reaches the element, so whichever of the 32 is the last
to write it leaves the stored byte there. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Reader Output Named Traffic

set_option maxRecDepth 64000

/-- A pair of a copy is one place of what it reads and of what it writes. -/
theorem paired {ps : List (Option Nat × Nat)} {f g : Nat → Option Loc} {ls ld : List Loc} {x y : Nat}
    (hls : (ps.filterMap fun p => p.1.map fun _ => p.2).mapM f = some ls) (hld : (ps.filterMap (·.1)).mapM g = some ld)
    (mem : (some y,x) ∈ ps) : ∃ (n : Nat) (l' l : Loc), f x = some l' ∧ g y = some l ∧ ls[n]? = some l' ∧ ld[n]? = some l := by
  induction ps generalizing ls ld with
  | nil => simp at mem
  | cons p ps ih =>
    obtain ⟨_|y',x'⟩ := p
    · exact ih (by simpa using hls) (by simpa using hld) (by simpa using mem)
    simp only [List.filterMap_cons,Option.map_some,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hls hld
    obtain ⟨a,ha,as,has,rfl⟩ := hls
    obtain ⟨b,hb,bs,hbs,rfl⟩ := hld
    rcases List.mem_cons.mp mem with e|mem
    · cases e
      exact ⟨0,a,b,ha,hb,rfl,rfl⟩
    obtain ⟨n,l',l,h₁,h₂,h₃,h₄⟩ := ih has hbs mem
    exact ⟨n+1,l',l,h₁,h₂,h₃,h₄⟩

section
set_option maxHeartbeats 8000000
theorem ship_lines : (List.range 4).all (fun s =>
    (Region.span (shipPC s+1) 1852 [shipPC s] []).check ships program.body) = true := by by_reduction
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Cells.Full v win) {t : Thread ℓ} {i j k p s q m r n y : Nat}
include F

omit F in
theorem ship_range (hs : s < 4) : 1226 ≤ shipPC s ∧ shipPC s ≤ 1845 := by interval_cases s <;> decide

/-- Each of the first 32 lanes makes each strip's copy in every finished visit. -/
theorem copy_at (four : 4 ≤ t.2.val/32) (first : t.2.val%128 < 32) (hs : s < 4) (close : Cells.Event v t 1852 i k) :
    ∃ k', Cells.Event v t (shipPC s) i k' := by
  have ok := List.all_eq_true.mp ship_lines s (List.mem_range.mpr hs)
  have range := ship_range hs
  obtain ⟨j,_,en,e,-⟩ := entered_by F (follows_ships v F.real first) close (Cells.epilogue h four) ok (by omega) le_rfl
    (by change 1130 < _; omega)
  rw [List.mem_singleton.mp en] at e
  exact ⟨j,e⟩

omit F in
theorem out_base (h : Host ℓ program a b c) : tensor ℓ program 1664 = c := by
  unfold tensor
  rw [h.maps.2.2.2.2.2.2]
  rfl

/-- **One byte of a strip's copy**: where it is read and where it is written. -/
theorem copied (hs : s < 4) (at_ : Cells.Event v t (shipPC s) i k) (four : 4 ≤ t.2.val/32) (tile : Tiled v t.1 i r n)
    (hq : q < 4) (hy : y < 128) (hm : m < 16) (row : 128*r+y < M ℓ) (col : 128*n+32*s+8*q+m/2 < N ℓ) :
    ∃ (rd wr : E) (p : Nat) (l : Loc), v.name wr = .unit t k 0 1 ∧ Shipping v rd t k s ∧ (∃ f fp, G.ev wr = .unit f ⟨fp,.copy rd⟩) ∧
      (G.fp rd)[p]? = some (octet t.1 (strip s+64*y+16*(q^^^(y/2%4))+m)) ∧ (G.fp wr)[p]? = some l ∧
      ℓ.allocLoc 1 (tensor ℓ program 1664 + 2*(N ℓ*(128*r+y)+(128*n+32*s+8*q+m/2)) + m%2) = some l := by
  have w := Full.out F
  have range := ship_range hs
  have live := at_.live
  obtain ⟨rd,wr,f,ps,ls,ld,nw,sh,read,ew,bytes,hls,hld⟩ := w.shipment hs live at_.line
  have size := h.sizes
  have small : r < 2^24 ∧ n < 2^24 := by omega
  obtain ⟨X₁,X₂,X₃⟩ := w.strip_corner four at_.visit live (tile t rfl four) hs at_.line
  have num {r x : Nat} (reg : ((v.run t).st k).regs r = some x) (small : x < 2^31) :
      toInt 32 (TState.num (ℓ.env program t.1 t.2) ((v.run t).st k) (.reg r)) = x := by
    rw [show TState.num (ℓ.env program t.1 t.2) ((v.run t).st k) (.reg r) = x from TState.num_of_val reg]
    unfold toInt; split <;> omega
  simp only [List.map_cons,List.map_nil] at bytes
  rw [num X₁ (by omega),num X₂ (by omega),num X₃ (by omega)] at bytes
  have mem := pair_of bytes (by unfold base strip PTX.ctaSharedWindow; omega) hq hy hm (by omega) (by omega)
  obtain ⟨p,l',l,la,lg,at₁,at₂⟩ := paired hls hld mem
  have la' : l' = octet t.1 (strip s+64*y+16*(q^^^(y/2%4))+m) := by
    have := Nat.xor_lt_two_pow (n := 2) (show q < 2^2 from hq) (show y/2%4 < 2^2 by omega)
    rw [base_add,base_add,base_add,h.located layout .here (by unfold strip; omega) (by decide) (Nat.mod_one _)] at la
    exact (Option.some.inj la).symm
  subst la'
  have loc := KDecoded.global_alloc (ps := params) rfl held_param lg
  refine ⟨rd,wr,p,l,nw,sh,⟨f,ld,ew⟩,read ▸ at₁,by rw [Exec.fp,ew]; exact at₂,?_⟩
  rw [out_base h,← loc]
  congr 1
  rw [show ((128*n+32*s : Nat) : Int)+8*q+(m/2 : Nat) = ((128*n+32*s+8*q+m/2 : Nat) : Int) by push_cast; ring,
    show ((128*r : Nat) : Int)+y = ((128*r+y : Nat) : Int) by push_cast; ring,Int.toNat_natCast,Int.toNat_natCast]
  ring

omit F in
theorem sheet_store (hs : s < 4) : (sheet s).store = storePC s := by interval_cases s <;> rfl

omit F in
theorem store_listed (hs : s < 4) (hq : q < 4) : storePC s+q ∈
    [1347,1484,1485,1486,1487,1594,1595,1596,1597,1705,1706,1707,1708,1822,1823,1824,1825] := by
  interval_cases s <;> interval_cases q <;> decide

/-- **Each stored half-word is copied to its element of the output and stays there.** -/
theorem bytes : BytesOf v := by
  intro t i k s q j e r n x st four hs hq hj he hx ends at_ name tiled row col
  have w := Full.out F
  rw [sheet_store hs] at at_
  -- the store's word
  obtain ⟨off,n',own,site,record,len,cells⟩ := w.emits at_.live (by rw [at_.line]; exact store_listed hs hq)
  rw [at_.line] at site
  obtain ⟨rfl,rfl⟩ := vector_only hs hq site
  obtain ⟨val,here⟩ := cells j hj
  have es := Prog.ev_own v.index.atName name (x := .acc ⟨Gemm.bytes t.1 (Traffic.vector t.2 s q+4*j) 4,.write .weak val⟩)
    (by rw [ownAt,record]; exact here)
  have stored_ : Stored v st t k (storePC s+q) (Traffic.vector t.2 s q) 4 := ⟨at_.line,at_.live,site,_,_,es⟩
  have byte : strip s+64*(t.2.val%128)+16*(q^^^(t.2.val%128/2%4))+(4*j+(2*e+x)) = Traffic.vector t.2 s q+4*j+(2*e+x) := by
    unfold Traffic.vector strip Traffic.cell
    rw [show t.2.val%128/2%4 = t.2.val/2%4 by omega]
    omega
  have place : (G.fp st)[2*e+x]? = some (octet t.1 (Traffic.vector t.2 s q+4*j+(2*e+x))) := by
    rw [Exec.fp,es]
    change (Gemm.bytes _ _ _)[_]? = _
    rw [Gemm.bytes,Dynamic.bytes,List.getElem?_map,List.getElem?_range (by omega)]; rfl
  have range : 512 ≤ Traffic.vector t.2 s q+4*j+(2*e+x) ∧ Traffic.vector t.2 s q+4*j+(2*e+x) < 33792 := by
    have := cell_bound (t := t.2.val) hq
    unfold Traffic.vector; omega
  -- the uses of barrier 1 before each
  have facts := sites_of (vec ℓ) s hs q hq
  have mine := w.turned at_.live
  rw [at_.line,facts.2.1,facts.2.2.1,visit_laps (Cells.epilogue h four) at_.visit at_.live.le] at mine
  have wf := v.admitted.wf
  -- the copy that a lane makes of its strip
  have lane (u : Fin 32) : ∃ k' wr l, v.name wr = .unit (Output.seat h t.1 u (by omega)) k' 0 1 ∧
      Cells.Event v (Output.seat h t.1 u (by omega)) (shipPC s) i k' ∧ G.Writes wr ∧ G.In wr l ∧ ¬G.IsInit wr ∧
      ℓ.allocLoc 1 (tensor ℓ program 1664 + 2*(N ℓ*(128*r+t.2.val%128)+(128*n+32*s+(2*(4*q+j)+e))) + x) = some l ∧
      Copies G (st,octet t.1 (Traffic.vector t.2 s q+4*j+(2*e+x))) (wr,l) := by
    generalize same : Output.seat h t.1 u (by omega) = t'
    have cta : t'.1 = t.1 := same ▸ rfl
    have number : t'.2.val = 128+u := same ▸ rfl
    have four' : 4 ≤ t'.2.val/32 := by omega
    obtain ⟨_,close⟩ := ends t' cta four'
    obtain ⟨k₁,ship₁⟩ := copy_at F four' (by omega) hs close
    obtain ⟨rd,wr,p,l,nw,sh,⟨f,fp,ew⟩,read,write,loc⟩ := copied F (y := t.2.val%128) (q := q) (m := 4*j+(2*e+x)) hs ship₁ four'
      (cta ▸ tiled) hq (Nat.mod_lt _ (by decide)) (by omega) row (by omega)
    rw [byte,cta] at read
    have its := w.turned ship₁.live
    rw [ship₁.line,facts.2.2.2.1,visit_laps (Cells.epilogue h four') ship₁.visit ship₁.live.le] at its
    obtain ⟨_,_,_,er,_⟩ := sh.ev
    have rf := staged_from F stored_ (home := t.1) (y := rd) (List.mem_of_getElem? place) range.1 range.2
      (by simp [Exec.Reads,Exec.acc?,er,Op.reads]) (List.mem_of_getElem? read) (by rintro ⟨_,_,no⟩; rw [er] at no; cases no)
      (by rintro ⟨_,_,_,_,_,no⟩; rw [er] at no; cases no) (by simp [Exec.Writes,Exec.acc?,er,Op.writes])
      (w.before_copy stored_ sh cta.symm four four' hq rfl (fun l hl => by
        simp only [Exec.In,Exec.fp,es,Ev.fp] at hl
        obtain ⟨m,_,rfl⟩ := List.mem_map.mp hl
        exact ⟨_,rfl⟩) (by rw [mine.2,its.2]; omega))
      (fun {e' i' off' n'} se later => w.after_copy sh se cta four' four hq rfl (by
        have more := (w.turned se.live).2
        rw [visit_laps (Cells.epilogue h four) at_.visit at_.live.le] at later
        have := Nat.mul_le_mul_left (uses (vec ℓ)) (show i+1 ≤ laps v t i' from later)
        rw [Nat.mul_succ] at this
        rw [its.2,more]
        have : 2*s+(vec ℓ).toNat+1 < uses (vec ℓ) := by unfold uses; omega
        omega))
    have ww : G.Writes wr := by simp [Exec.Writes,Exec.acc?,ew,Op.writes]
    exact ⟨k₁,wr,l,nw,ship₁,ww,List.mem_of_getElem? write,(by rintro ⟨_,_,no⟩; rw [ew] at no; cases no),
      (by rw [← loc]; congr 1; omega),rd,p,rf,ww,read,write,.inl ⟨f,fp,ew⟩⟩
  choose k' wr l' nw ship' ww inl' ni loc' chain using lane
  -- the last of the 32
  have one u : l' u = l' 0 := Option.some.inj ((loc' u).symm.trans (loc' 0))
  simp only [one] at inl' loc' chain
  generalize l' 0 = l at inl' loc' chain
  let later u u' := G.co (wr u') (wr u)
  have : IsTrans _ later := ⟨fun u _ u' a b => wf.co_trans _ _ _ b a ⟨l,inl' u',inl' u⟩⟩
  have : Std.Irrefl later := ⟨fun u => wf.co_irrefl _⟩
  obtain ⟨u,-,last⟩ := (Finite.wellFounded_of_trans_of_irrefl later).has_min Set.univ ⟨0,trivial⟩
  refine ⟨l,_,wr u,loc' 0,place,.single (chain u),ww u,fun w₂ in₂ co => ?_⟩
  have w₂w := (wf.co_wf _ _ co).2.1
  by_cases init : G.IsInit w₂
  · exact wf.co_irrefl _ (wf.co_trans _ _ _ co (wf.co_init _ _ init (ww u) ⟨l,in₂,inl' u⟩ (by rintro rfl; exact ni u init)) ⟨l,inl' u,inl' u⟩)
  have out : Outer l := by obtain ⟨_,_,_,_,_,eq⟩ := allocLoc_byte (loc' 0); exact .inl ⟨_,_,eq⟩
  have sent {e} (we : G.Writes e) (ne : ¬G.IsInit e) (ie : G.In e l) := (w.outer_access (.inr we) ne ie out).resolve_right
    fun no => no.1 we
  obtain ⟨_,_,_,p₁⟩ := sent (ww u) (ni u) (inl' u)
  obtain ⟨t₂,i₂,_,p₂⟩ := sent w₂w init in₂
  obtain ⟨cta,rfl,n',_,in₁,in₂',_⟩ := w.same_place p₁ p₂
  cases p₁.name.symm.trans (nw u)
  obtain rfl : n' = i := (visit_laps (Cells.epilogue h p₁.four) in₁ p₁.live.le).symm.trans
    (visit_laps (Cells.epilogue h p₁.four) (ship' u).visit p₁.live.le)
  have first := w.first p₂.small p₂.pc p₂.live
  have four₂ := p₂.four
  have small : t₂.2.val < 256 := t₂.2.isLt.trans_eq (Scheduler.threads h)
  obtain ⟨u₂,rfl⟩ : ∃ u₂ : Fin 32, Output.seat h t.1 u₂ (u₂.isLt.trans (by decide)) = t₂ :=
    ⟨⟨t₂.2.val%128,first⟩,Prod.ext cta (Fin.ext (by change 128+t₂.2.val%128 = _; omega))⟩
  obtain rfl := w.same_record four₂ in₂' (ship' u₂).visit p₂.live (ship' u₂).live
    (p₂.pc.trans (p₁.pc.symm.trans ((ship' u).line.trans (ship' u₂).line.symm)))
  obtain rfl := v.index.inj (p₂.name.trans (nw u₂).symm)
  exact last u₂ trivial co

/-- A write of global memory is a strip's copy. -/
theorem sent_of {e : E} {l : Loc} (we : G.Writes e) (ne : ¬G.IsInit e) (ie : G.In e l) (global : G.space l = .global) :
    ∃ t i s, Sent v e t i s l := by
  have ⟨_,_,_,_,_,_,_,space,_⟩ := v.index.part.events
  rw [space] at global
  have other : (ℓ.prog program).space l ≠ .shared ∧ (ℓ.prog program).space l ≠ .tmem ∧ (ℓ.prog program).space l ≠ .res := by
    rw [global]; decide
  exact ((Full.out F).outer_access (.inr we) ne ie (outer_of other)).resolve_right fun no => no.1 we

/-- **The kernel writes no other byte of global memory.** -/
theorem reach : ∀ w l, G.Writes w → ¬G.IsInit w → G.In w l → G.space l = .global →
    ∃ t < 2 * M ℓ * N ℓ, ℓ.allocLoc 1 (tensor ℓ program 1664 + t) = some l := by
  intro e l we ne ie global
  have w := Full.out F
  obtain ⟨t,i,s,sent⟩ := sent_of F we ne ie global
  have range := ship_range sent.small
  obtain ⟨_,z,x,y,o,-,-,hx,hy,ho,inx,iny,loc⟩ := sent.cell
  refine ⟨2*(N ℓ*(128*z.1+y)+(128*z.2+32*s+x))+o,?_,?_⟩
  · have := Nat.mul_le_mul_left (N ℓ) (show 128*z.1+y+1 ≤ M ℓ from iny)
    rw [Nat.mul_succ] at this
    rw [Nat.mul_assoc,Nat.mul_comm (M ℓ)]
    omega
  rw [out_base h,← loc]
  congr 1
  unfold cellAt
  ring

/-- **Such a write names each byte once.** -/
theorem once : ∀ w l, G.Writes w → ¬G.IsInit w → G.In w l → G.space l = .global → (G.fp w).Nodup := by
  intro e l we ne ie global
  obtain ⟨t,i,s,sent⟩ := sent_of F we ne ie global
  obtain ⟨_,wr,_,ps,_,ld,nw,-,-,ev,bytes,-,hld⟩ := (Full.out F).shipment sent.small sent.live sent.pc
  obtain rfl : wr = e := v.index.inj (nw.trans sent.name.symm)
  rw [Exec.fp,ev]
  change ld.Nodup
  obtain ⟨len,each⟩ := mapM_getElem? hld
  refine List.nodup_iff_getElem?_ne_getElem?.mpr fun p q lt hq same => ?_
  rw [← each p,← each q,List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at same
  have there : ld[q]? = some ld[q] := List.getElem?_eq_getElem hq
  rw [← each q,List.getElem?_eq_getElem (by omega)] at there
  have a := KDecoded.global_alloc (ps := params) rfl held_param (same.trans there)
  have b := KDecoded.global_alloc (ps := params) rfl held_param there
  exact (List.nodup_iff_getElem?_ne_getElem?.mp (pairs_once bytes)) p q lt (by omega) (by
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega),KLaunch.allocLoc_inj a b])

end Lachesis.Gemm.Result
