import Kernels.SparseAttention.GeometryShared
import Kernels.SparseAttention.Box
import Proofs.Kit.Host

/-! # Packed reads of the initial query and cache buffers

A read of a partly unwritten query is still numeric. Its written
positions agree with the initial bytes, and the other bytes remain
unconstrained. -/

namespace Lachesis.SparseAttention.Box
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {u rd : E} {fp : List Loc} {v : Val} {p n a y : Nat}

def Original (X : Exec (ids (Thread k) Nat Nat Loc) E) (fp : List Loc) : Prop :=
  ∀ l ∈ fp, ∀ wr, X.Writes wr → X.In wr l → X.IsInit wr

private theorem heap_value {l : Loc} (h : k.allocLoc 1 a = some l) :
    k.init d l = .leftover ∨ ∃ x < 256, k.init d l = .num x := by
  obtain ⟨i,A,hA,_,_,rfl⟩ := allocLoc_byte h
  simp only [KLaunch.init,Loc.init,hA,Option.bind_some]
  cases ix : A.init (a-A.base) with
  | none => exact .inl rfl
  | some b => exact .inr ⟨_,b.isLt,rfl⟩

private theorem host_value (k : KLaunch) (d : KDecoded) (a : Nat) :
    (k.init d (hostAt k a)).obj = false := by
  unfold hostAt
  cases h : k.allocLoc 1 a with
  | none => rfl
  | some l =>
    rw [Option.getD_some]
    rcases heap_value (d := d) h with eq | ⟨_,_,eq⟩ <;> rw [eq] <;> rfl

theorem written_byte (H : Setup k d) (hw : k.Written p n) (ha : p ≤ a ∧ a < p+n) :
    k.init d (hostAt k a) = .num (byte k d a) ∧ byte k d a < 256 := by
  have buf : k.Buffer p n := by
    obtain ⟨A,hA,lo,hi,_⟩ := hw
    exact ⟨A,hA,lo,hi⟩
  have loc := buffer H buf ha
  obtain ⟨x,hx,eq⟩ := (heap_value (d := d) loc).resolve_left (KLaunch.Written.init H.admits hw ha loc)
  simp only [byte,loc,Option.map_some,eq,hx,and_self]

theorem written_half (H : Setup k d) (hw : k.Written p n) (ha : p ≤ a ∧ a+1 < p+n) :
    bf k d a < 2^16 ∧ ∀ y < 2, (Val.num (bf k d a)).part 8 y = some (byte k d (a+y)) := by
  have lo := (written_byte H hw (a := a) (by omega)).2
  have hi := (written_byte H hw (a := a+1) (by omega)).2
  unfold bf
  refine ⟨by omega,?_⟩
  intro y hy
  rcases (by omega : y = 0 ∨ y = 1) with rfl|rfl <;> simp only [Val.part,bits,Nat.add_zero,Nat.mul_zero,pow_zero,Nat.div_one] <;> congr 1 <;> omega

theorem host_read (exe : (k.prog d).Executes runs X) (wf : X.WF)
    (read : X.ev rd = .unit u ⟨fp,.read .weak (.feed .src) v⟩)
    (heap : ∀ l ∈ fp, ∃ a, l = hostAt k a) (orig : Original X fp) :
    ∃ N, v = .num N ∧ ∀ i a x, fp[i]? = some (hostAt k a) → k.init d (hostAt k a) = .num x →
      x < 256 → (Val.num N).part 8 i = some x := by
  have hr : X.Reads rd := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have hf : X.fp rd = fp := by rw [Exec.fp,read]
  have hv : X.rv rd = v := by rw [Exec.rv,Exec.acc?,read]; rfl
  have src {l wr} (edge : X.rf wr l rd) : X.ev wr = .init l (k.init d l) := by
    obtain ⟨writes,_,inW,inR⟩ := wf.rf_wf _ _ _ edge
    rw [Exec.In,hf] at inR
    obtain ⟨b,w,eq⟩ := orig _ inR wr writes inW
    rw [Exec.In,Exec.fp,eq] at inW
    obtain rfl := List.mem_singleton.mp inW
    have val : w = k.init d l := exe.initial_value eq
    rw [val] at eq
    exact eq
  have ans := wf.rv_wf rd hr
  rw [hf,hv] at ans
  rcases ans with ⟨obj,w,l,edge,eq⟩ | ⟨⟨N,hN,_⟩,sl⟩
  · have hl := (wf.rf_wf _ _ _ edge).2.2.2
    rw [Exec.In,hf] at hl
    obtain ⟨a,rfl⟩ := heap l hl
    rw [eq,Exec.wv,src edge] at obj
    change (k.init d (hostAt k a)).obj = true at obj
    rw [host_value] at obj
    cases obj
  · refine ⟨N,hN,fun i a x pos val small => ?_⟩
    obtain ⟨w,edge⟩ := wf.rf_total rd (hostAt k a) hr
      (by rw [Exec.In,hf]; exact List.mem_of_getElem? pos)
    have ev := src edge
    have width : (X.space (hostAt k a)).bits = 8 := by
      rw [exe.space]
      unfold hostAt
      cases loc : k.allocLoc 1 a with
      | none => rfl
      | some l =>
        obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte loc
        rfl
    have e := (sl _ _ edge).2 i 0 x pos (by rw [Exec.fp,ev]; rfl)
      (by rw [width,Exec.wv,ev,val]
          change some (x / 2^0 % 2^8) = some x
          rw [pow_zero,Nat.div_one,Nat.mod_eq_of_lt (show x < 2^8 from small)])
    rw [width,hN] at e
    exact e

end Lachesis.SparseAttention.Box
