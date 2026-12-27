import Kernels.SparseAttention.SoftTraceFinish
import Kernels.SparseAttention.OutputFinal

/-! # The statistic seen by the caller -/

namespace Lachesis.SparseAttention.Soft
open Front Box
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {x : Lane}
  {a : Ending} {r m i off v : Nat} {xs : List Tree.Item}

theorem Site.stat (h : Site xs i m (Tree.store 4 (wordsAt k off 4 1) [v] .done))
    (hv : v < 2^32) :
    ∃ x, xs[i]? = some x ∧
      x.recd = ⟨[[.acc ⟨(wordsAt k off 4 1).flatten,.write .weak v⟩]],[]⟩ := by
  obtain ⟨x,hx,rec,-⟩ := h
  refine ⟨x,hx,?_⟩
  have eq : x.recd =
      ⟨[[.acc ⟨(wordsAt k off 4 1).flatten,.write .weak (v%2^32)⟩]],[]⟩ := rec.effect
  rwa [Nat.mod_eq_of_lt hv] at eq

theorem Ending.Facts.lse_width (facts : a.Facts t x) (ht : t.2.val < 64) : a.lse < 2^32 := by
  obtain ⟨_,z,_,hfma,eq⟩ := (facts.stats ht).2
  rw [eq]
  split
  · decide
  · exact AluOp.gives_f32_lt hfma

theorem stat_inside {which : Arr} {h : Nat} {l : Loc} (H : Setup k d)
    (kind : which = .mx ∨ which = .lse) (hr : r < rows k) (hh : h < 64)
    (hl : l ∈ (wordsAt k (which.addr k + 4*(64*r+h)) 4 1).flatten) :
    ∃ z < which.size k, k.allocLoc 1 (which.addr k + z) = some l := by
  change l ∈ (List.range 4).map (fun y => hostAt k (which.addr k + 4*(64*r+h) + y)) at hl
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hl
  have := List.mem_range.mp hy
  have size : which.size k = rows k * 256 := by rcases kind with rfl|rfl <;> rfl
  refine ⟨4*(64*r+h)+y,by omega,?_⟩
  rw [← Nat.add_assoc]
  exact Box.buffer H (H.host.buffers which) (by omega)

theorem Ending.Facts.final {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E} {cp : E}
    (facts : a.Facts t x) (H : Setup k d) (wf : X.WF) (space : X.space = d.V.spaceOf)
    (hr : r < rows k) (ht : t.2.val < 64)
    (write : X.ev cp = .own t (t,i) 0
      (.acc ⟨(wordsAt k (Arr.lse.addr k + 4*(64*r+t.2.val)) 4 1).flatten,.write .weak a.lse⟩))
    (only : ∀ l ∈ X.fp cp, ∀ e, X.Writes e → ¬X.IsInit e → X.In e l → e = cp) :
    Final k X (Arr.lse.addr k + 4*(64*r+t.2.val)) 4 a.lse := by
  let addr := Arr.lse.addr k + 4*(64*r+t.2.val)
  have alloc (y : Nat) (hy : y < 4) : k.allocLoc 1 (addr+y) = some (hostAt k (addr+y)) :=
    Box.buffer H (H.host.buffers .lse) (by unfold addr; simp only [Arr.size]; omega)
  have fp : X.fp cp = (List.range 4).map fun y => hostAt k (addr+y) := by
    rw [Exec.fp,write]
    rfl
  have idx (y : Nat) (hy : y < 4) : (X.fp cp)[y]? = some (hostAt k (addr+y)) := by
    rw [fp,List.getElem?_map,List.getElem?_range hy,Option.map_some]
  have hw : X.Writes cp := by rw [Exec.Writes,Exec.acc?,write]; rfl
  have hn : ¬X.IsInit cp := by rintro ⟨_,_,he⟩; rw [write] at he; cases he
  have val : X.wv cp = .num a.lse := by rw [Exec.wv,Exec.acc?,write]; rfl
  refine Output.final_of_unique wf space alloc (facts.lse_width ht) hw hn val ?_
    (fun y hy => only _ (List.mem_of_getElem? (idx y hy))) (fun y hy => ⟨y,idx y hy,rfl⟩)
  rw [fp]
  refine List.Nodup.map_on (fun y hy z hz eq => ?_) List.nodup_range
  have left := alloc y (List.mem_range.mp hy)
  rw [eq] at left
  exact Nat.add_left_cancel (Front.allocLoc_inj left (alloc z (List.mem_range.mp hz)))

end Lachesis.SparseAttention.Soft

#print axioms Lachesis.SparseAttention.Soft.Ending.Facts.final
