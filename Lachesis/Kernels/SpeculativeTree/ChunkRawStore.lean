import Kernels.SpeculativeTree.ChunkRaw
import Kernels.SpeculativeTree.ChunkOutput

/-! # A chunk output address does not depend on the data register

Even if the store faults with the data register unset, the attempt
uses only the already determined address. -/

namespace Lachesis.SpeculativeTree.Chunk.Raw
open Front Lachesis.Flow

variable {S : Launches}

def Plane (x : Batch) (t : S.Thread) (ls : List Location) : Prop :=
  ∃ a i, (a = Tensor.sums ∨ a = .valid) ∧ i < x.length a ∧
    ls = arrayBytes (S:=S) S.launches[t.1].ℓ x t a (a.width*i) a.width

def Bounded (x : Batch) (t : S.Thread) (r : Record) : Prop :=
  ∀ a : Access Location Empty .thread, .acc a ∈ r.own.flatten → a.op.writes →
    (∀ l ∈ a.fp, internal t l) ∨ Plane x t a.fp

variable {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 1)
theorem Local.bounded {x : Batch} {r : Record} (h : Local t r) : Bounded x t r :=
  fun a ha hw => .inl (h a ha hw)

theorem Bounded.fail {x : Batch} {r : Record} (h : Bounded x t r) : Bounded x t r.fail := by
  intro a ha
  apply h
  simpa [StepOut.fail] using ha

variable {s z : State} {r : Record} {a : Tensor} {index d u : Nat}
include H in
private theorem normal (ha : a = .sums ∨ a = .valid)
    (hi : index < (calls (t.1.val/3)).length a)
    (hc : (S.prog.env t).code[s.pc]? =
      some (none,.st .weak (.sp .global) a.width (.disp d 64 0) [.reg u]))
    (hd : s.regs d = some ((calls (t.1.val/3)).addr a index))
    (hv : Valid (S.prog.env t) s r z) :
    Bounded (calls (t.1.val/3)) t r ∧ z = s.adv := by
  obtain ⟨ls,vs,hl,_,hr,hz⟩ := valid_stv hc hv
  rw [num_disp hd,Nat.mod_eq_of_lt (H.addr_lt64 t a index hi)] at hl
  obtain rfl := Option.some.inj (hl.symm.trans (H.elements_word t a index hi))
  refine ⟨?_,hz⟩
  intro b hb _
  rw [hr] at hb
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at hb
  obtain ⟨⟨fp,v⟩,hfp,eq⟩ := hb
  cases eq
  exact .inr ⟨a,index,ha,hi,List.mem_singleton.mp (List.of_mem_zip hfp).1⟩

variable {T : Track (S.prog.env t) (fun _ => True)} {i j pc m : Nat}
  {b : Regs} {rs : List (Nat × Record)}
include H ht in
theorem attempt (p : T.Walk i j pc m b rs) (ha : a = .sums ∨ a = .valid)
    (hi : index < (calls (t.1.val/3)).length a)
    (hp : Nat.blt pc 293 = true)
    (hc : chunkText.line pc = (none,.st .weak (.sp .global) a.width (.disp d 64 0) [.reg u]))
    (hd : b.lookup d = some ((calls (t.1.val/3)).addr a index)) :
    Bounded (calls (t.1.val/3)) t (T.recd j) ∧
    T.Walk i (j+1) (pc+1) m b (rs ++ [(j,T.recd j)]) := by
  have h := H.chunk_text (t:=t) ht
  have line := p.here.fetch h hp hc
  have pre := p.here.kn hd
  have out : Bounded (calls (t.1.val/3)) t (T.recd j) ∧ T.state (j+1) = (T.state j).adv := by
    rcases T.next j (p.live h hp) with v | f
    · exact normal H ha hi line pre v
    generalize T.recd j = r, T.state (j+1) = z at f ⊢
    cases f with
    | error c hline _ =>
      cases line.symm.trans hline
      exact ⟨Bounded.fail (by simp [Bounded]),rfl⟩
    | @unset _ _ _ _ full _ hline _ fill does left =>
      cases line.symm.trans hline
      obtain ⟨ok,eq⟩ := normal H ha hi (s:={T.state j with regs := full})
        line (fill d _ pre) does
      subst eq
      have reg := fun k => left k (by simp [Instr.dsts])
      exact ⟨ok.fail,by rw [funext reg]; rfl⟩
  exact ⟨out.1,p.path.act (p.live h hp) rfl,by rw [out.2]; exact p.here.next⟩

end Lachesis.SpeculativeTree.Chunk.Raw
