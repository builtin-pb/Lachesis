import Proofs.Snapshot.Fp4Gemm.HandleClosedE

/-! # Past the gate

A thread that came to its gate as its tape says is, from there on, in one of its table's worlds, whatever its loads return and
wherever it fails. So its writes to shared memory miss the word, and it is never at the allocation again. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State Took)

theorem Role.Ok.sure {r : Role} (ok : r.Ok) : Role.sure ⟨r.rank,r.w,true⟩ = true := by
  obtain ⟨rank,w,win⟩ := r
  have mem : ∃ a ∈ ([⟨0,4,true⟩,⟨1,4,true⟩,⟨0,5,true⟩,⟨1,5,true⟩] ++ [⟨0,0,true⟩,⟨0,1,true⟩,⟨1,0,true⟩,⟨1,1,true⟩] : List Role), a = ⟨rank,w,true⟩ := by
    have := ok.1; have := ok.2
    simp at *; omega
  obtain ⟨_,mem,rfl⟩ := mem
  exact List.all_eq_true.mp (List.all_append.trans (by rw [others_sure,epilogue_sure]; rfl)) _ mem

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool} {rs : List (StepOut Loc)} {g k : Nat} {c : Slot}

theorem kind_tid (h : Host ℓ) (ne : kind t ≠ 5) : t.2.val ∈ (role t true).tids := by
  have := t.2.isLt
  have := h.threads
  have what : kind t = 0 ∧ t.2.val < 32 ∨ kind t = 1 ∧ 32 ≤ t.2.val ∧ t.2.val < 128 ∨ kind t = 4 ∧ 128 ≤ t.2.val ∧ t.2.val < 160 := by
    revert ne; unfold kind; split_ifs <;> omega
  rcases what with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> simp only [Role.tids,role,e,Nat.reduceEqDiff,OfNat.ofNat_ne_zero,one_ne_zero,ite_true,ite_false,
    List.mem_range,List.mem_range'_1] <;> omega

theorem stands_fit {s : State} (h : FitsFields (rho ℓ (rank t) (kind t) t.2.val (pair t) 0 0) (role t true).stands s) :
    FitsFields (index' t.2.val) (role t true).stands s := fun d v m => by
  obtain ⟨n,hn,fit⟩ := h d v m
  refine ⟨n,hn,?_⟩
  obtain ⟨a,-,e⟩ := List.mem_map.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  refine Flow.fits_term.mpr (Eq.trans ?_ (Flow.fits_term.mp fit))
  dsimp only
  split <;> first
    | rfl
    | (unfold Role.warp; split <;> rfl)

/-- **What a thread's line does past its gate.** -/
theorem Host.beyond (h : Host ℓ) (x : Trace ((ℓ.prog program).env t) rs) (start : x.st 0 = ((ℓ.prog program).env t).start)
    (hc : (tape t win)[g]? = some c) (spot : c.spot = gate t) (prior : ∀ m < g, ∀ a : Slot, (tape t win)[m]? = some a → a.Good x m)
    (le : g ≤ k) (hk : k < rs.length) : ∃ q i, program.body[(x.st k).pc]? = some (q,i) ∧ if kind t = 5 then calm i = true else
      mute i = true ∨ ∃ w a len q o v, aims i = some (w,a,len) ∧ (x.st k).val ((ℓ.prog program).env t) a = some (place q o) ∧ Names t w q v ∧
        clear o len = true ∧ (w = .sp .shared → 1024 ≤ o ∧ o + len ≤ 33792) := by
  obtain ⟨n,c',hc',spot',_,all⟩ := gate_at h t win
  obtain rfl : g = n := (sorted_index (tape_sorted t win) hc hc').2.mp (spot.trans spot'.symm)
  obtain ⟨pc,clean,fit⟩ := all x start prior
  have sure := (Host.kind_role t true).sure
  change Role.sure (role t true) = true at sure
  simp only [Role.sure,Bool.and_eq_true] at sure
  obtain ⟨⟨shut,pass⟩,first⟩ := sure
  have window : (role t true).setting.window = ((ℓ.prog program).env t).window := (h.window t).symm
  have map : (role t true).setting.mapa = ((ℓ.prog program).env t).mapa := by
    change _ = mapaOf (PTX.vol ℓ.cluster)
    rw [h.volume]; rfl
  obtain ⟨w,mem,hw⟩ : Within (role t true).worlds (index' t.2.val) (x.st k) :=
    Within.stays x window map size shut ⟨_,by rw [pc]; exact List.contains_iff_mem.mp first,stands_fit fit⟩ clean le hk.le
  obtain ⟨q,i,site,_⟩ := Issued.frame (x.step (List.getElem?_eq_getElem hk))
  refine ⟨q,i,site,?_⟩
  have here := lines.get pass site
  rw [Nat.zero_add] at here
  have some' : ((role t true).worlds (x.st k).pc).isEmpty = false := by
    cases e : (role t true).worlds (x.st k).pc with
    | nil => rw [e] at mem; cases mem
    | cons _ _ => rfl
  rw [some',Bool.false_or] at here
  by_cases five : kind t = 5
  · rw [ite_eq_left five]
    rwa [ite_eq_left (show (role t true).w = 5 from five)] at here
  rw [ite_eq_right five]
  rw [ite_eq_right (show (role t true).w ≠ 5 from five),Bool.or_eq_true] at here
  refine here.imp_right fun here => ?_
  have miss := List.all_eq_true.mp here w mem
  unfold Role.misses at miss
  dsimp only at miss
  split at miss
  swap; · cases miss
  rename_i sp a len aim
  split at miss
  swap; · cases miss
  rename_i tm look
  have miss := List.all_eq_true.mp miss _ (kind_tid h five)
  have window' : (role t true).rank * PTX.ctaSharedWindow = ((ℓ.prog program).env t).window := (h.window t).symm
  rw [window'] at look
  obtain ⟨n,hn,eq⟩ := hw.holds.read (e := (ℓ.prog program).env t) (fun _ => rfl) look
  rw [← Flow.fits_term.mp eq] at hn
  generalize tm.eval (index' t.2.val) = n at miss hn
  simp only [fine,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at miss
  obtain ⟨⟨lo,cl⟩,side⟩ := miss
  have there : n = place (n / 16777216) (n % 16777216 - 1024) := by unfold place; omega
  rcases side with ⟨rfl,pr⟩ | ⟨⟨rfl,own⟩,area⟩
  · exact ⟨_,a,len,_,_,_,aim,by rw [← there]; exact hn,.pair _ pr,cl,fun e => by cases e⟩
  · refine ⟨_,a,len,_,_,t.1.val,aim,by rw [← there]; exact hn,?_,cl,fun _ => by omega⟩
    rw [own]; exact .own

end Lachesis.Fp4
