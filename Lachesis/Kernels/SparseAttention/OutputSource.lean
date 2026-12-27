import Kernels.SparseAttention.OutputObserve
import Proofs.Kit.LemLast

/-! # Reading the vector writes of one output batch -/

namespace Lachesis.SparseAttention.Output
open Front Box

variable {c s w j h v z l : Nat}

theorem in_bank (hw : w < 2) (hj : j < 4) (hh : h < 64) (hv : v < 8) (hz : z < 16) :
    sm c (dest s (64*w+h) j v + z) ∈ Head.out.bank c s (strip w j) := by
  have hb := byte_at (s := s) (l := 64*w+h) (x := z/2) (y := z%2)
    (by omega) hj hv (by omega) (by omega)
  rw [Nat.div_add_mod,show (64*w+h)%64 = h by omega,show (64*w+h)/64 = w by omega,
    Nat.add_assoc] at hb
  rw [hb]
  have hp : (h,8*v+z/2,z%2) ∈ indices 64 64 := mem_indices.mpr ⟨hh,show 8*v+z/2 < 64 by omega,show z%2 < 2 by omega⟩
  exact List.mem_map.mpr ⟨_,hp,rfl⟩

theorem same_vector {c' s' l' j' v' : Nat} {a : Loc}
    (hs : s < 3) (hl : l < 128) (hj : j < 4) (hv : v < 8)
    (hs' : s' < 3) (hl' : l' < 128) (hj' : j' < 4) (hv' : v' < 8)
    (ha : a ∈ smBytesAt c (dest s l j v) 16)
    (ha' : a ∈ smBytesAt c' (dest s' l' j' v') 16) :
    c = c' ∧ s = s' ∧ l = l' ∧ j = j' ∧ v = v' := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp ha'
  rw [List.mem_range] at hx hy
  obtain ⟨_,cta,offset⟩ := Loc.byte.inj eq
  have key := byte_at (s := s) (x := x/2) (y := x%2) hl hj hv (by omega) (by omega)
  rw [Nat.div_add_mod] at key
  have hh : l%64 < 64 := by omega
  have hu := strip_lt (b := l/64) (by omega) hj
  have he : 64*strip (l/64) j+8*v+x/2 < 512 := by omega
  have hz : x%2 < 2 := by omega
  obtain ⟨_,xl,xj,xv,_⟩ := (chunk_eq hs hs hl hj hv hx hh he hz).mp key
  obtain ⟨se,yl,yj,yv,_⟩ := (chunk_eq hs' hs hl' hj' hv' hy hh he hz).mp (offset.trans key)
  exact ⟨(Prod.mk.inj (Option.some.inj cta)).1.symm,se.symm,
    xl.trans yl.symm,xj.trans yj.symm,xv.trans yv.symm⟩

variable {k : KLaunch} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
  {u rd : E} {val : Val} {vs : Nat → Nat → Nat}

/-- The order proof only needs to consider competing writes at each
vector's footprint. One such comparison controls all sixteen bytes. -/
theorem observe (ha : X.Admitted) (hw : w < 2) (hj : j < 4)
    (read : X.ev rd = .unit u ⟨Head.out.bank c s (strip w j),.read .weak (.feed .src) val⟩)
    (src : ∀ h < 64, ∀ v < 8, ∃ wr t n,
      X.ev wr = .own t (t,n) 0
        (.acc ⟨smBytesAt c (dest s (64*w+h) j v) 16,.write .weak (vs h v)⟩) ∧
      X.Cause wr rd ∧
      ∀ y, X.Writes y → ¬X.IsInit y → X.Overlap y wr → y ≠ wr →
        X.Cause y wr ∨ X.Cause rd y) :
    Observed X rd c s w j vs := by
  have hr : X.Reads rd := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have hn : ¬X.IsInit rd := by rintro ⟨_,_,eq⟩; rw [read] at eq; cases eq
  intro h hh v hv
  obtain ⟨wr,t,n,ev,order,last⟩ := src h hh v hv
  have fp : X.fp wr = smBytesAt c (dest s (64*w+h) j v) 16 := by rw [Exec.fp,ev]; rfl
  have value : X.wv wr = .num (vs h v) := by rw [Exec.wv,Exec.acc?,ev]; rfl
  have writes : X.Writes wr := by rw [Exec.Writes,Exec.acc?,ev]; rfl
  have ni : ¬X.IsInit wr := by rintro ⟨_,_,eq⟩; rw [ev] at eq; cases eq
  have ne : wr ≠ rd := by rintro rfl; rw [ev] at read; cases read
  refine ⟨wr,fp,value,?_⟩
  intro z hz
  have inW : X.In wr (sm c (dest s (64*w+h) j v + z)) := by
    rw [Exec.In,fp]
    exact List.mem_map.mpr ⟨z,List.mem_range.mpr hz,rfl⟩
  have inR : X.In rd (sm c (dest s (64*w+h) j v + z)) := by
    rw [Exec.In,Exec.fp,read]
    exact in_bank hw hj hh hv hz
  obtain ⟨x,edge⟩ := ha.wf.rf_total _ _ hr inR
  have eq := LemLast.reads_last ha edge hn writes inW ni ne order
    (fun y wy iy ny ey _ => last y wy ny ⟨_,iy,inW⟩ ey)
  rwa [eq] at edge

end Lachesis.SparseAttention.Output
