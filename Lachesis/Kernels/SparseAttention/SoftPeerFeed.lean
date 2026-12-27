import Kernels.SparseAttention.SoftTraceSite
import Proofs.Kit.LemLast
import Proofs.Kit.Param

/-! # A shared-memory result, from the producer's recorded store

The consumer can issue a vector read in a single stage. Its component
number identifies the actual read event. For a partial read, the
component's offset is measured in bytes within the larger store. -/

namespace Lachesis.SparseAttention.Soft
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {runs : Thread k → List Rec}
  {s t : Thread k} {w x : Tree.Item} {j c o W a n v : Nat}

/-- The two records identify the store and load. The ordering is
required only for writes that touch the selected store's bytes. -/
def Feed (X : Exec (ids (Thread k) Nat Nat Loc) E) (runs : Thread k → List Rec)
    (s t : Thread k) (w x : Tree.Item) (j : Nat) : Prop :=
  ∃ i p, (runs s)[i]? = some w.recd ∧ (runs t)[p]? = some x.recd ∧
    ∀ wr rd store load v,
      ownAt runs s i 0 0 = some (.acc ⟨store,.write .weak v⟩) →
      ownAt runs t p 0 j = some (.acc ⟨load,.read .weak .ret (x.told.own j)⟩) →
      X.ev wr = .own s (s,i) 0 (.acc ⟨store,.write .weak v⟩) →
      X.ev rd = .own t (t,p) 0 (.acc ⟨load,.read .weak .ret (x.told.own j)⟩) →
      X.Cause wr rd ∧ ∀ l ∈ X.fp wr, ∀ y, X.Writes y → X.In y l → ¬X.IsInit y → y ≠ wr →
        X.Cause y wr ∨ X.Cause rd y

theorem Feed.word (src : Feed X runs s t w x j)
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (store : w.recd.own[0]?.bind (·[0]?) =
      some (.acc ⟨smBytesAt c o W,.write .weak (v%2^(8*W))⟩))
    (load : x.recd.own[0]?.bind (·[j]?) =
      some (.acc ⟨smBytesAt c (o+a) n,.read .weak .ret (x.told.own j)⟩))
    (fit : a+n ≤ W) :
    values n x.told x.pick j = bits v (8*a) (8*n) := by
  obtain ⟨i,p,hw,hx,ordered⟩ := src
  have sw : ownAt runs s i 0 0 =
      some (.acc ⟨smBytesAt c o W,.write .weak (v%2^(8*W))⟩) := by
    simp only [ownAt,hw,Option.bind_some]; exact store
  have sr : ownAt runs t p 0 j =
      some (.acc ⟨smBytesAt c (o+a) n,.read .weak .ret (x.told.own j)⟩) := by
    simp only [ownAt,hx,Option.bind_some]; exact load
  obtain ⟨wr,write⟩ := exe.own_event sw
  obtain ⟨rd,read⟩ := exe.own_event sr
  obtain ⟨before,last⟩ := ordered wr rd _ _ _ sw sr write read
  have wf := ha.wf
  have r : X.Reads rd := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have fw : X.fp wr = smBytesAt c o W := by rw [Exec.fp,write]; rfl
  have fr : X.fp rd = smBytesAt c (o+a) n := by rw [Exec.fp,read]; rfl
  have vw : X.wv wr = .num (v%2^(8*W)) := by rw [Exec.wv,Exec.acc?,write]; rfl
  have vr : X.rv rd = x.told.own j := by rw [Exec.rv,Exec.acc?,read]; rfl
  have ne : wr ≠ rd := by rintro rfl; rw [Exec.Reads,Exec.acc?,write] at r; contradiction
  have srcByte (l : Loc) (hl : l ∈ X.fp rd) : X.rf wr l rd := by
    have hit : X.In wr l := by
      rw [fr] at hl
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hl
      have := List.mem_range.mp hy
      rw [Exec.In,fw]
      exact List.mem_map.mpr ⟨a+y,List.mem_range.mpr (by omega),by rw [Nat.add_assoc]⟩
    obtain ⟨z,edge⟩ := wf.rf_total rd l r hl
    have init : ¬X.IsInit wr := by rintro ⟨_,_,e⟩; rw [write] at e; cases e
    have written : X.Writes wr := by rw [Exec.Writes,Exec.acc?,write]; rfl
    have clean : ¬X.IsInit rd := by rintro ⟨_,_,e⟩; rw [read] at e; cases e
    have eq := LemLast.reads_last ha edge clean written hit init ne before
      (fun y h i n d _ => last l hit y h i n d)
    rwa [eq] at edge
  have ret := wf.rv_wf rd r
  rw [vr,fr] at ret
  rcases ret with ⟨obj,y,l,edge,eq⟩ | ⟨⟨z,eq,_⟩,parts⟩
  · have h := srcByte l (wf.rf_wf _ _ _ edge).2.2.2
    rw [eq,wf.rf_unique _ _ _ _ edge h,vw] at obj
    cases obj
  unfold values
  rw [eq]
  change z % 2^(8*n) = v / 2^(8*a) % 2^(8*n)
  rw [← bits_mod v (8*W) (8*a) (8*n) (by omega),pow_mul 2 8 n,pow_mul 2 8 a]
  change z%256^n = ((v%2^(8*W))/256^a)%256^n
  refine mod_of_bytes _ _ _ fun y hy => ?_
  have rp : (smBytesAt c (o+a) n)[y]? = some (sm c (o+a+y)) := by
    rw [smBytesAt,List.getElem?_map,List.getElem?_range hy,Option.map_some]
  have wp : (X.fp wr)[a+y]? = some (sm c (o+a+y)) := by
    rw [fw,smBytesAt,List.getElem?_map,List.getElem?_range (by omega : a+y < W),
      Option.map_some,Nat.add_assoc]
  have edge := srcByte _ (by rw [fr]; exact List.mem_of_getElem? rp)
  have space : (X.space (sm c (o+a+y))).bits = 8 := by rw [exe.space]; rfl
  have get := (parts wr _ edge).2 y (a+y) ((v%2^(8*W))/256^(a+y)%256) rp wp
    (by rw [space,vw,part_eight])
  rw [space,eq,part_eight] at get
  rw [Nat.div_div_eq_div_mul,← pow_add]
  exact Option.some.inj get

end Lachesis.SparseAttention.Soft
