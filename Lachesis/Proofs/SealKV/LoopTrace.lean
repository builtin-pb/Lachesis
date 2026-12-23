import Proofs.SealKV.PieceTrace

/-! The main loop and the scalar tail consume the stored pieces in order. -/

namespace Lachesis.SealKV

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {sh : Shape} {t : Thread ℓ} {rs : List (StepOut Loc)}
  {x : Tape (env ℓ d t) rs} {e : Fin 4}

structure Replay (x : Tape (env ℓ d t) rs) (sh : Shape) : Prop where
  decode : decodeKernelText text = .ok d
  contract : Contract ℓ d sh
  split : splitRow ℓ (row t)
  reads : ∀ r ∈ rs, Reads ℓ d r
  exit : Exited (env ℓ d t) (x.st rs.length)

private def frames (d : KDecoded) (pcs : List Nat) : Bool :=
  pcs.all fun pc => (d.body[pc]?).any fun l =>
    [50,51,53,54,55,56].all fun r => !(Instr.dsts l.2).contains r

private theorem frame_words {p : Nat} {pcs : List Nat} {q : MergeWords}
    (hf : frames d pcs = true) (hl : x.Live (p+pcs.length))
    (hc : ∀ j pc, pcs[j]? = some pc → (x.st (p+j)).pc = pc)
    (hq : AtWords e (x.st p) q) : AtWords e (x.st (p+pcs.length)) q := by
  have hkeep (r : Nat) (hr : r ∈ [50,51,53,54,55,56]) :=
    keeps_reg (x := x) (r := r) hl (by
      intro j hj
      have hz := List.all_eq_true.mp hf _ (List.getElem_mem hj)
      obtain ⟨z,hz',hw⟩ := (Option.any_eq_true _ _).mp hz
      have hpc := hc j _ (List.getElem?_eq_getElem hj)
      exact ⟨z,by rw [hpc]; exact hz',by simpa using List.all_eq_true.mp hw r hr⟩)
  exact ⟨(hkeep 50 (by simp)).trans hq.1,(hkeep 51 (by simp)).trans hq.2.1,
    (hkeep _ (by fin_cases e <;> decide)).trans hq.2.2⟩

private def setupRegs' : Bindings :=
  [(50,some (.lit maskedWord)),(51,some (.lit 0)),(53,some (.lit 0)),
   (54,some (.lit 0)),(55,some (.lit 0)),(56,some (.lit 0))]

private def startCut (tail : Bool) (pc : Nat) (b : Bank) : Bool :=
  (if tail then arrives 179 pieceRegs [(23,.lit 0)] pc b else
    arrives 66 (headerRegs false) [(23,.lit 0),(24,mainSlot),(25,mainRemain)] pc b) &&
  realizes b (bindTo []) (fun _ => true) setupRegs'

private theorem start_checked :
    (decodeKernelText text).toOption.any (fun d => [false,true].all fun tail =>
      Path.check d.body (simplify (setupTests tail)) 66 (startCut tail) 22 44 (bank setupRegs) []) = true := by
  native_decide

private theorem start_path (hdec : decodeKernelText text = .ok d) (tail : Bool) :
    Path.check d.body (simplify (setupTests tail)) 66 (startCut tail) 22 44 (bank setupRegs) [] = true := by
  have h := start_checked
  rw [hdec] at h
  exact List.all_eq_true.mp (show [false,true].all _ = true from h) tail (by cases tail <;> decide)

private theorem start_words {s : State} {b : Bank} {ρ : Valuation}
    (hb : Holds ρ b s) (h : realizes b (bindTo []) (fun _ => true) setupRegs' = true) :
    AtWords e s ⟨maskedWord,0,0⟩ := by
  have hh := hb.realizes (ρ' := ρ) (fun _ _ => rfl) h
  obtain ⟨m,hm,hem⟩ := hh (d := 50) (v := some (.lit maskedWord)) (by rw [getElem?_bank]; decide +kernel)
  obtain ⟨l,hl,hel⟩ := hh (d := 51) (v := some (.lit 0)) (by rw [getElem?_bank]; decide +kernel)
  have hr : (bank setupRegs')[accumReg e]? = some (some (.lit 0)) := by
    rw [getElem?_bank]; fin_cases e <;> decide +kernel
  obtain ⟨a,ha,hea⟩ := hh hr
  rw [← fits_term.mp hem] at hm
  rw [← fits_term.mp hel] at hl
  rw [← fits_term.mp hea] at ha
  exact ⟨hm,hl,ha⟩

private theorem setup (h : Replay x sh) {i : Nat}
    (hi : x.Live i) (hp : (x.st i).pc = 44) (hb : Holds (vals t) (bank setupRegs) (x.st i)) :
    let tail := decide (countFor t < 4)
    ∃ j, x.Live j ∧ AtWords e (x.st j) ⟨maskedWord,0,0⟩ ∧
      if tail then (x.st j).pc = 179 ∧ Holds (vals t) (bank pieceRegs) (x.st j)
      else (x.st j).pc = 66 ∧ Holds (vals t) (bank (headerRegs false)) (x.st j) := by
  let tail := decide (countFor t < 4)
  have hd := Decoded.of h.decode
  obtain ⟨pcs,b,_,hl,hcut,hbank,_⟩ := segment_trace hd h.contract.cluster x (start_path h.decode tail) hp hi.2 hb
    (setup_correct h.contract h.split) noAccess h.reads hi.1 h.exit
  obtain ⟨hcut',hzero⟩ := Bool.and_eq_true_iff.mp hcut
  refine ⟨i+pcs.length,hl,start_words hbank hzero,?_⟩
  cases he : tail
  · have hm : arrives 66 (headerRegs false) [(23,.lit 0),(24,mainSlot),(25,mainRemain)]
        (x.st (i+pcs.length)).pc b := by simpa only [he,Bool.false_eq_true,ite_false] using hcut'
    change (if tail then _ else _)
    rw [he]
    exact initial_main_arrival h.contract h.split hm hbank
  · have ht : arrives 179 pieceRegs [(23,.lit 0)] (x.st (i+pcs.length)).pc b := by simpa [he] using hcut'
    change (if tail then _ else _)
    rw [he]
    exact initial_tail_arrival ht hbank

private def tailFrames (d : KDecoded) : Bool :=
  (Path.counters d.body (simplify []) 182 3 179 (bank pieceRegs) []).any (frames d)

private def latchFrames (d : KDecoded) (tail more left : Bool) : Bool :=
  (Path.counters d.body (simplify (latchTests tail more left)) (if tail then 215 else 179)
    (if tail then 5 else 7) (if tail then 210 else 172) (bank (headerRegs tail)) []).any (frames d)

private theorem frames_checked :
    (decodeKernelText text).toOption.any (fun d => tailFrames d &&
      [false,true].all fun tail => [false,true].all fun more => [false,true].all fun left =>
        latchFrames d tail more left) = true := by native_decide

private theorem frames_at (hdec : decodeKernelText text = .ok d) :
    tailFrames d = true ∧ ∀ tail more left, latchFrames d tail more left = true := by
  have h := frames_checked
  rw [hdec] at h
  simp only [Except.toOption,Option.any,Bool.and_eq_true] at h
  exact ⟨h.1,fun tail more left =>
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.2 tail (by cases tail <;> decide))
      more (by cases more <;> decide)) left (by cases left <;> decide)⟩

private theorem tail_setup (h : Replay x sh) {i p : Nat} (hp : p = mainCount t)
    (hi : x.Live i) (hpc : (x.st i).pc = 179) (hb : Holds (vals t p) (bank pieceRegs) (x.st i))
    {q : MergeWords} (hq : AtWords e (x.st i) q) :
    ∃ j, x.Live j ∧ (x.st j).pc = 182 ∧ Holds (vals t p true) (bank (headerRegs true)) (x.st j) ∧
      AtWords e (x.st j) q := by
  have hd := Decoded.of h.decode
  obtain ⟨pcs,b,hpcs,hl,hcut,hbank,hpc'⟩ := segment_trace hd h.contract.cluster x hd.tailSetup hpc hi.2 hb
    (noRules _) noAccess h.reads hi.1 h.exit
  have hframe := (frames_at h.decode).1
  rw [tailFrames,hpcs,Option.any] at hframe
  obtain ⟨hnext,hnew⟩ := tail_arrival h.contract h.split hp hcut hbank
  exact ⟨i+pcs.length,hl,hnext,hnew,frame_words hframe hl hpc' hq⟩

private theorem latch (h : Replay x sh) {i p : Nat} {tail : Bool}
    (hle : p+stride tail ≤ limit t tail) (hi : x.Live i) (hp : (x.st i).pc = if tail then 210 else 172)
    (hb : Holds (vals t p tail) (bank (headerRegs tail)) (x.st i))
    {q : MergeWords} (hq : AtWords e (x.st i) q) :
    let more := decide (p+stride tail < limit t tail)
    let left := decide (countFor t%4 ≠ 0)
    ∃ j b, x.Live j ∧ AtWords e (x.st j) q ∧ Holds (vals t p tail) b (x.st j) ∧
      (if more then arrives (if tail then 182 else 66) (headerRegs tail) (advance tail)
       else if !tail && left then arrives 179 pieceRegs (advance tail)
       else arrives 215 finishRegs) (x.st j).pc b := by
  let more := decide (p+stride tail < limit t tail)
  let left := decide (countFor t%4 ≠ 0)
  have hd := Decoded.of h.decode
  obtain ⟨pcs,b,hpcs,hl,hcut,hbank,hpc⟩ := segment_trace hd h.contract.cluster x (hd.latch tail more left) hp hi.2 hb
    (latch_correct h.contract h.split hle) noAccess h.reads hi.1 h.exit
  have hh := (frames_at h.decode).2 tail more left
  rw [latchFrames,hpcs,Option.any] at hh
  exact ⟨i+pcs.length,b,hl,frame_words hh hl hpc hq,hbank,hcut⟩

private def Finish (x : Tape (env ℓ d t) rs) (e : Fin 4) : Prop :=
  ∃ j q, x.Live j ∧ (x.st j).pc = 215 ∧ AtWords e (x.st j) q ∧
    Prefix ℓ (row t) (4*lane t+e.val) (countFor t) q

private theorem tail (h : Replay x sh) (p : Nat) (hp : p < countFor t) {i : Nat}
    (hi : x.Live i) (hpc : (x.st i).pc = 182)
    (hb : Holds (vals t p true) (bank (headerRegs true)) (x.st i))
    {q : MergeWords} (hq : AtWords e (x.st i) q)
    (hf : Prefix ℓ (row t) (4*lane t+e.val) p q) : Finish x e := by
  have hleaf : p+pieceOffset (4 : Fin 5) < countFor t := by simpa [pieceOffset] using hp
  obtain ⟨j,q',_,hj,hpc',hf',hb',hq',hpre⟩ := piece_step h.decode h.contract h.split hleaf hpc hi.2 hb
    h.reads hi.1 h.exit e hq hf
  have hle : p+stride true ≤ limit t true := by simpa [stride,limit] using Nat.succ_le_of_lt hp
  obtain ⟨k,b,hk,hqₖ,hbₖ,hcut⟩ := latch h hle ⟨hj,hf'⟩ hpc' hb' hq'
  by_cases hmore : p+1 < countFor t
  · have ha : arrives 182 (headerRegs true) (advance true) (x.st k).pc b := by
      simpa [stride,limit,hmore] using hcut
    obtain ⟨hp',hb'⟩ := advance_arrival h.contract h.split (p := p) (tail := true)
      (by simpa [stride] using hmore.le) ha hbₖ
    exact tail h (p+1) hmore hk hp' hb' hqₖ hpre
  · have ha : arrives 215 finishRegs [] (x.st k).pc b := by
      simpa [stride,limit,hmore] using hcut
    have hz : p+1 = countFor t := by omega
    exact ⟨k,q', (hk), (arrival_same (j' := 0) ha hbₖ).1, hqₖ,
      by change Prefix ℓ (row t) (4*lane t+e.val) (p+1) q' at hpre; rwa [hz] at hpre⟩
termination_by countFor t-p
decreasing_by omega

private theorem unrolled (h : Replay x sh) (p : Nat) (hp : p+4 ≤ mainCount t) (hm : p%4 = 0)
    {i : Nat} (hi : x.Live i) (hpc : (x.st i).pc = 66)
    (hb : Holds (vals t p) (bank (headerRegs false)) (x.st i))
    {q : MergeWords} (hq : AtWords e (x.st i) q)
    (hf : Prefix ℓ (row t) (4*lane t+e.val) p q) : Finish x e := by
  have hn : mainCount t ≤ countFor t := Nat.div_mul_le_self (countFor t) 4
  obtain ⟨i₁,q₁,_,h₁,hc₁,hf₁,hb₁,hq₁,hp₁⟩ :=
    piece_step (site := 0) (p := p) h.decode h.contract h.split (by dsimp [pieceOffset]; omega)
      hpc hi.2 hb h.reads hi.1 h.exit e hq hf
  obtain ⟨i₂,q₂,_,h₂,hc₂,hf₂,hb₂,hq₂,hp₂⟩ :=
    piece_step (site := 1) (p := p) h.decode h.contract h.split (by dsimp [pieceOffset]; omega)
      hc₁ hf₁ (change_log hb₁) h.reads h₁ h.exit e hq₁ (by simpa [pieceOffset] using hp₁)
  obtain ⟨i₃,q₃,_,h₃,hc₃,hf₃,hb₃,hq₃,hp₃⟩ :=
    piece_step (site := 2) (p := p) h.decode h.contract h.split (by dsimp [pieceOffset]; omega)
      hc₂ hf₂ (change_log hb₂) h.reads h₂ h.exit e hq₂
      (by simpa [pieceOffset,Nat.add_assoc] using hp₂)
  obtain ⟨i₄,q₄,_,h₄,hc₄,hf₄,hb₄,hq₄,hp₄⟩ :=
    piece_step (site := 3) (p := p) h.decode h.contract h.split (by dsimp [pieceOffset]; omega)
      hc₃ hf₃ (change_log hb₃) h.reads h₃ h.exit e hq₃
      (by simpa [pieceOffset,Nat.add_assoc] using hp₃)
  have hb₀ : Holds (vals t p false) (bank (headerRegs false)) (x.st i₄) := change_log hb₄
  obtain ⟨j,b,hj,hqj,hbj,hcut⟩ := latch h (p := p) (tail := false) hp ⟨h₄,hf₄⟩ hc₄ hb₀ hq₄
  have hp₄' : Prefix ℓ (row t) (4*lane t+e.val) (p+4) q₄ := by simpa [pieceOffset,Nat.add_assoc] using hp₄
  by_cases hmore : p+4 < mainCount t
  · have ha : arrives 66 (headerRegs false) (advance false) (x.st j).pc b := by
      simpa [stride,limit,hmore] using hcut
    obtain ⟨hpc₅,hb₅⟩ := advance_arrival h.contract h.split (p := p) (tail := false)
      (by dsimp [stride]; omega) ha hbj
    have hmain' : p+4+4 ≤ mainCount t := by unfold mainCount at hp hmore ⊢; omega
    exact unrolled h (p+4) hmain' (by omega) hj hpc₅ hb₅ hqj hp₄'
  · have hstop : p+4 = mainCount t := by omega
    by_cases hleft : countFor t%4 ≠ 0
    · have ha : arrives 179 pieceRegs (advance false) (x.st j).pc b := by
        simpa [stride,limit,hmore,hleft] using hcut
      obtain ⟨hpc₅,hb₅⟩ := advance_arrival h.contract h.split (p := p) (tail := false)
        (by dsimp [stride]; omega) ha hbj
      obtain ⟨k,hk,hpcₖ,hbₖ,hqₖ⟩ := tail_setup h hstop hj hpc₅ hb₅ hqj
      exact tail h (p+4) (by unfold mainCount at hstop; omega) hk hpcₖ hbₖ hqₖ hp₄'
    · have ha : arrives 215 finishRegs [] (x.st j).pc b := by simpa [stride,limit,hmore,hleft] using hcut
      have hz : p+4 = countFor t := by unfold mainCount at hstop; omega
      exact ⟨j,q₄,hj,(arrival_same (j' := 0) ha hbj).1,hqj,by simpa only [hz] using hp₄'⟩
termination_by countFor t-p
decreasing_by omega

/-- Every complete tape of a split row reaches its f32 epilogue with
one arithmetic update per unmasked piece of the selected column. -/
theorem loop_finish (h : Replay x sh) : Finish x e := by
  have hd := Decoded.of h.decode
  obtain ⟨i,hi,hpc,hb⟩ := split_entry hd h.contract x h.split h.reads h.exit
  obtain ⟨j,hj,hq,hcase⟩ := setup (e := e) h hi hpc hb
  have hp := (count_bounds h.contract h.split).1
  by_cases htail : countFor t < 4
  · have ht : (x.st j).pc = 179 ∧ Holds (vals t) (bank pieceRegs) (x.st j) := by
      simpa [htail] using hcase
    have hzero : 0 = mainCount t := by unfold mainCount; omega
    obtain ⟨k,hk,hpcₖ,hbₖ,hqₖ⟩ := tail_setup h hzero hj ht.1 ht.2 hq
    exact tail h 0 (by omega) hk hpcₖ hbₖ hqₖ .start
  · have hm : (x.st j).pc = 66 ∧ Holds (vals t) (bank (headerRegs false)) (x.st j) := by
      simpa [htail] using hcase
    exact unrolled h 0 (by unfold mainCount; omega) rfl hj hm.1 hm.2 hq .start

#print axioms loop_finish

end Lachesis.SealKV
