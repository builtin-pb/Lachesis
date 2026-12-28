import Kernels.SpeculativeTree.ChunkRaw
import Kernels.SpeculativeTree.ChunkOutput
import Kernels.SpeculativeTree.Sites

/-! # The final prediction address does not depend on the data register

Even if the store faults with the data register unset, the attempt
uses only the already determined address. -/

namespace Lachesis.SpeculativeTree.Last.Raw
open Front Lachesis.Flow Chunk.Raw

variable {S : Launches}

def Destination (x : Batch) (t : S.Thread) (ls : List Location) : Prop :=
  ∃ a i, (a = Tensor.predict) ∧ i < x.length a ∧
    ls = arrayBytes (S:=S) S.launches[t.1].ℓ x t a (a.width*i) a.width

def Bounded (x : Batch) (t : S.Thread) (r : Record) : Prop :=
  ∀ a : Access Location Empty .thread, .acc a ∈ r.own.flatten → a.op.writes →
    (∀ l ∈ a.fp, internal t l) ∨ Destination x t a.fp

variable {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 2)
theorem Local.bounded {x : Batch} {r : Record} (h : Local t r) : Bounded x t r :=
  fun a ha hw => .inl (h a ha hw)

theorem Bounded.fail {x : Batch} {r : Record} (h : Bounded x t r) : Bounded x t r.fail := by
  intro a ha
  apply h
  simpa [StepOut.fail] using ha

variable {s z : State} {r : Record} {a : Tensor} {index d u : Nat}
include H in
private theorem normal (ha : a = .predict)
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
theorem attempt (p : T.Walk i j pc m b rs) (ha : a = .predict)
    (hi : index < (calls (t.1.val/3)).length a)
    (hp : Nat.blt pc 681 = true)
    (hc : finalText.line pc = (none,.st .weak (.sp .global) a.width (.disp d 64 0) [.reg u]))
    (hd : b.lookup d = some ((calls (t.1.val/3)).addr a index)) :
    Bounded (calls (t.1.val/3)) t (T.recd j) ∧
    T.Walk i (j+1) (pc+1) m b (rs ++ [(j,T.recd j)]) := by
  have h := H.final_text (t:=t) ht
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


include H ht in
theorem pointer (p : T.Walk i j 674 m b rs)
    (sup : Supplied (S:=S) t.1 (T.recd j)) :
    ∃ r, T.Walk i (j+1) 675 m ((623,(calls (t.1.val/3)).ptr .predict)::b)
      (rs ++ [(j,r)]) ∧ Bounded (calls (t.1.val/3)) t r := by
  obtain ⟨param,arg,hn,hal,inst⟩ := (show ArgLines S.launches[t.1].d finalText.line 674 0 623 1
    by rw [H.final_program ht]; exact finalText.at674) 0 (by decide)
  have h := H.final_text (t:=t) ht
  let v := (calls (t.1.val/3)).ptr .predict
  have hav : S.launches[t.1].ℓ.args[0]? = some v := by rw [(H.final_shape ht).2.2.2]; rfl
  have small : v < 256^param.size := by
    exact (H.admits t.1).sizes param v
      (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨arg,hav⟩))
  have hv : (S.launches[t.1].ℓ.arg 0).field 0 param.size = v := by
    rw [KLaunch.arg, List.getD_eq_getElem?_getD, hav]
    simp [Nat.field, Nat.mod_eq_of_lt small]
  have mem := H.param_bytes t (List.mem_of_getElem? arg) hn hal (Nat.zero_mod param.size) (by omega)
  have ha : opd 0 b (.imm param.base) = some (param.base + 0) := rfl
  have step (u : Told) (c : Pick) :
      Instr.step (S.prog.env t) (T.state j) u c (.ld .weak (.sp .param) param.size [623] (.imm param.base)) =
      some (Dispatch.argumentRead (S := S) t.1 param 0 param.size (u.own 0),
        ((T.state j).set 623 ((u.own 0).loaded param.size (c.num 0))).adv) := by
    simp only [Instr.step,loadStep,p.here.kn.opd h ha, Option.bind_eq_bind, Option.bind_some,
      List.length_cons,List.length_nil,Nat.zero_add,Env.elems_one,mem,Option.map_some]
    rfl
  obtain ⟨u,c,hs⟩ := T.took (p.here.fetch h rfl inst) ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u c)))
  have read := (sup 0 param 0 param.size _ arg (by omega) hr).trans (congrArg Val.num hv)
  rw [read] at hr hz
  have lt : v < 2^(8*param.size) := by
    rw [← hv,Nat.field,pow_mul]
    exact Nat.mod_lt _ (by positivity)
  rw [Val.loaded,Nat.mod_eq_of_lt lt] at hz
  exact ⟨_,⟨p.path.act (p.live h rfl) hr,by rw [hz]; exact (p.here.set _ _).next⟩,
    by simp [Bounded,argumentRead,Op.writes]⟩

end Lachesis.SpeculativeTree.Last.Raw
