import Kernels.SparseAttention.SoftFamilyLinks

/-! # Four mask producers supply the word read by a softmax lane

The read is one 32-bit event. Each byte has its own 8-bit producer and
its own last-write argument. Only now does the selection predicate
determine the word used in the score update. -/

namespace Lachesis.SparseAttention.Soft
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
  {runs : Thread k → List Rec} {c : Fin k.nctas} {r I : Nat}

def MaskSource (X : Exec (ids (Thread k) Nat Nat Loc) E) (rd : E) (l : Loc) (v : Nat) : Prop :=
  ∃ wr s n, X.ev wr = .own s (s,n) 0 (.acc ⟨[l],.write .weak (v%2^8)⟩) ∧
    X.Cause wr rd ∧ ∀ y, X.Writes y → X.In y l → ¬X.IsInit y → y ≠ wr →
      X.Cause y wr ∨ X.Cause rd y

def Family.MaskOrder (F : Family k runs c r I) (X : Exec (ids (Thread k) Nat Nat Loc) E) : Prop :=
  ∀ b < 2, ∀ h < 64, ∀ j < tiles k r,
    let t := F.thread b h
    let i := ((F.lane b h).stage j).body.pos 9
    ∀ rd v, X.ev rd = .own t (t,i) 0
      (.acc ⟨smBytesAt c (229376+8*((I+j)%3)+4*b) 4,.read .weak .ret v⟩) →
    ∀ u < 4, MaskSource X rd (sm c (229376+8*((I+j)%3)+(4*b+u))) (maskByte k r (64*j+8*(4*b+u)))

private theorem readMask {t : Thread k} {i o j b : Nat} {rd : E} {v : Val}
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (read : X.ev rd = .own t (t,i) 0 (.acc ⟨smBytesAt c (o+4*b) 4,.read .weak .ret v⟩))
    (source : ∀ u < 4, MaskSource X rd (sm c (o+(4*b+u))) (maskByte k r (64*j+8*(4*b+u))))
    (pick : Nat) : v.loaded 4 pick = maskWord k r (64*j+32*b) := by
  have wf := ha.wf
  have hr : X.Reads rd := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have fr : X.fp rd = smBytesAt c (o+4*b) 4 := by rw [Exec.fp,read]; rfl
  have vr : X.rv rd = v := by rw [Exec.rv,Exec.acc?,read]; rfl
  have clean : ¬X.IsInit rd := by rintro ⟨_,_,e⟩; rw [read] at e; cases e
  have nth (u : Nat) (hu : u < 4) : (smBytesAt c (o+4*b) 4)[u]? = some (sm c (o+(4*b+u))) := by
    rw [smBytesAt,List.getElem?_map,List.getElem?_range hu,Option.map_some,Nat.add_assoc]
  have src (u : Nat) (hu : u < 4) :
      ∃ wr, X.rf wr (sm c (o+(4*b+u))) rd ∧ X.fp wr = [sm c (o+(4*b+u))] ∧
        X.wv wr = .num (maskByte k r (64*j+8*(4*b+u))%2^8) := by
    obtain ⟨wr,s,n,write,before,last⟩ := source u hu
    have hit : X.In wr (sm c (o+(4*b+u))) := by simp [Exec.In,Exec.fp,write,Ev.fp]
    have init : ¬X.IsInit wr := by rintro ⟨_,_,e⟩; rw [write] at e; cases e
    have written : X.Writes wr := by rw [Exec.Writes,Exec.acc?,write]; rfl
    have ne : wr ≠ rd := by rintro rfl; rw [Exec.Reads,Exec.acc?,write] at hr; contradiction
    obtain ⟨z,edge⟩ := wf.rf_total rd (sm c (o+(4*b+u))) hr
      (by rw [Exec.In,fr]; exact List.mem_of_getElem? (nth u hu))
    have eq := LemLast.reads_last ha edge clean written hit init ne before
      (fun y h i n d _ => last y h i n d)
    rw [eq] at edge
    exact ⟨wr,edge,by rw [Exec.fp,write]; rfl,by rw [Exec.wv,Exec.acc?,write]; rfl⟩
  have ret := wf.rv_wf rd hr
  rw [vr,fr] at ret
  rcases ret with ⟨obj,y,l,edge,eq⟩ | ⟨⟨z,eq,_⟩,parts⟩
  · have hl := (wf.rf_wf _ _ _ edge).2.2.2
    rw [Exec.In,fr] at hl
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
    rw [Nat.add_assoc] at edge
    obtain ⟨wr,h,_,vw⟩ := src u (List.mem_range.mp hu)
    rw [eq,wf.rf_unique _ _ _ _ edge h,vw] at obj
    cases obj
  rw [eq]
  change z%256^4 = maskWord k r (64*j+32*b)
  rw [← Nat.mod_eq_of_lt (MaskUse.bound k r (64*j+32*b))]
  refine mod_of_bytes z (maskWord k r (64*j+32*b)) 4 fun u hu => ?_
  obtain ⟨wr,edge,fw,vw⟩ := src u hu
  have space : (X.space (sm c (o+(4*b+u)))).bits = 8 := by rw [exe.space]; rfl
  have pos : (X.fp wr)[0]? = some (sm c (o+(4*b+u))) := by rw [fw]; rfl
  have get := (parts wr _ edge).2 u 0 (maskByte k r (64*j+8*(4*b+u))%256) (nth u hu) pos
    (by rw [space,vw,part_eight]; simp)
  rw [space,eq,part_eight] at get
  have byte := MaskUse.byte (k := k) (r := r) (j := 64*j+32*b) hu
  rw [bits,pow_mul,show 64*j+32*b+8*u = 64*j+8*(4*b+u) by omega] at byte
  rw [Option.some.inj get,← byte]
  exact Nat.mod_mod _ _

theorem Family.masks (F : Family k runs c r I)
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted) (order : F.MaskOrder X) : F.Masks := by
  intro b hb h hh j hj
  have step := (F.valid b hb h hh).steps j hj
  obtain ⟨w,iw,mask,eq⟩ := step.sites.mask
  let t := F.thread b h
  let i := ((F.lane b h).stage j).body.pos 9
  have get : ownAt runs t i 0 0 = some (.acc
      ⟨smBytesAt c (229376+8*((I+j)%3)+4*b) 4,.read .weak .ret (w.told.own 0)⟩) := by
    have half : wp t/2 = b := by unfold t; rw [F.warp hb hh]; omega
    have ev : w.recd = ⟨[[.acc ⟨smBytesAt t.1 (maskAt t (I+j)) 4,
        .read .weak .ret (w.told.own 0)⟩]],[]⟩ := mask.effect
    rw [maskAt,half,show t.1 = c from F.block _ hb _ hh] at ev
    rw [own_at (step.body.hit iw),ev]; rfl
  obtain ⟨rd,read⟩ := exe.own_event get
  rw [eq]
  exact readMask exe ha read (order b hb h hh j hj rd _ read) _

end Lachesis.SparseAttention.Soft
#print axioms Lachesis.SparseAttention.Soft.Family.masks
