import Kernels.SparseAttention.GeometryShared
import Kernels.SparseAttention.GeometryPipeline

/-! # The Q copy and its use by the score products

The copy's write in Tensor Memory has the value of the entire source
read. A product consumes it in 32-bit cells. Its logical 16-bit entries
are the same two halves in the same order. -/

namespace Lachesis.SparseAttention.Layout
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {off m s i s' : Nat}
    {xs : List Tree.Item} {pos : Nat → Nat} {cp p : Issue E}

structure Copied (X : Exec (ids (Thread k) Nat Nat Loc) E)
    (t : Thread k) (s i : Nat) (p : Issue E) : Prop where
  head : X.ev p.issuer = .own t (t,p.n) 0 (.issue (.tcCp true))
  read : X.ev (p.event 0) = .unit p.issuer ⟨keys t.1 s i,.read .weak (.feed .src) (p.item.told.unit 0 0)⟩
  write : X.ev (p.event 1) = .unit p.issuer ⟨rectangle t.1 (qCol i) 128 8,.copy (p.event 0)⟩

theorem cp_site (exe : (k.prog d).Executes runs X)
    (site : Soft.Site xs off m (Tree.cp t.1 s i .done))
    (atRun : Tree.Positions (runs t) xs pos) :
    ∃ p : Issue E, p.n = pos off ∧ xs[off]? = some p.item ∧ (runs t)[p.n]? = some p.item.recd ∧
      Copied X t s i p := by
  obtain ⟨y,hy,hr,obs,_⟩ := site.record atRun
  have eq := obs.effect
  dsimp only at eq
  have atCp := hr
  rw [eq] at atCp
  obtain ⟨j,ix,head,_,ev,_⟩ := exe.unit_events atCp
  exact ⟨⟨y,pos off,j,ix⟩,rfl,hy,hr,head,
    ev 0 ⟨keys t.1 s i,.read .weak (.feed .src) (y.told.unit 0 0)⟩ rfl,
    ev 1 ⟨rectangle t.1 (qCol i) 128 8,.copy 0⟩ rfl⟩

theorem Copied.input {W : Nat → Nat → Nat}
    (h : Copied X t s i cp) (prod : Issued X t (qk s' i) (Numerics.dot wsKey Numerics.blackwell)
      (rectangle t.1 (qCol i) 128 8) (keys t.1 s' i) (dst t.1 400 128) p)
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted) (lt : cp.n < p.n)
    (src : ∀ r < 128, ∀ z < 16, W r z < 2^16 ∧ ∀ y < 2, ByteOf X (cp.event 0)
      (sm t.1 (kv s (r%64) (feature (r/64) (16*i+z)) y)) (W r z) y)
    (last : ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w (cp.event 1) → w ≠ cp.event 1 → ¬X.SameUnit (p.event 0) w →
      X.Cause w (cp.event 1) ∨ X.Cause (p.event 0) w) :
    ∃ V, p.item.told.unit 0 0 = .num V ∧
      ∀ r < 128, ∀ z < 16, bits V (16*(16*r+z)) 16 = W r z := by
  have space : X.space = d.V.spaceOf := by rw [exe.space]; rfl
  obtain ⟨N,hN,hW⟩ := shared16 ha.wf space h.read src
  have value : X.wv (cp.event 1) = .num N := by
    rw [Exec.wv,Exec.acc?,h.write]
    change X.rv (cp.event 0) = .num N
    rw [Exec.rv,Exec.acc?,h.read]
    exact hN
  have reads : X.Reads (p.event 0) := by rw [Exec.Reads,Exec.acc?,prod.a]; rfl
  have writes : X.Writes (cp.event 1) := by rw [Exec.Writes,Exec.acc?,h.write]; rfl
  have hn : ¬X.IsInit (p.event 0) := by rintro ⟨_,_,eq⟩; rw [prod.a] at eq; cases eq
  have hi : ¬X.IsInit (cp.event 1) := by rintro ⟨_,_,eq⟩; rw [h.write] at eq; cases eq
  have ne : cp.event 1 ≠ p.event 0 := by
    intro eq
    rw [eq,Exec.Writes,Exec.acc?,prod.a] at writes
    cases writes
  have source (l : Loc) (hl : l ∈ rectangle t.1 (qCol i) 128 8) :
      X.rf (cp.event 1) l (p.event 0) := by
    have inW : X.In (cp.event 1) l := by rw [Exec.In,Exec.fp,h.write]; exact hl
    have inR : X.In (p.event 0) l := by rw [Exec.In,Exec.fp,prod.a]; exact hl
    obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp hl
    have cause := pipeline exe lt h.head prod.head h.write prod.a hl hl rfl
      (by intro; nofun) (by intro; nofun)
    obtain ⟨w,edge⟩ := ha.wf.rf_total _ _ reads inR
    have eq := unit_source ha prod.a edge hn writes inW hi ne cause
      (fun w hw hit ni ne => last w hw ni ⟨_,hit,inW⟩ ne)
    rwa [eq] at edge
  obtain ⟨V,hV,sl⟩ := packed ha.wf prod.a (fun l hl => ⟨_,_,source l hl,value⟩)
  refine ⟨V,hV,fun r hr z hz => ?_⟩
  have pos := q_at (c := t.1) (i := i) hr hz
  have part := sl _ _ _ (8*r+z/2) _ (source _ (List.mem_of_getElem? pos)) value pos
    (by rw [Exec.fp,h.write]; exact pos)
  rw [space] at part
  have hw : bits V (32*(8*r+z/2)) 32 = bits N (32*(8*r+z/2)) 32 := Option.some.inj part
  rw [←q_half V r hz,hw,q_half N r hz,hW r hr z hz]

end Lachesis.SparseAttention.Layout
