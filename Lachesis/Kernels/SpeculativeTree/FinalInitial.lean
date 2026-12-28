import Kernels.SpeculativeTree.ChunkInitial
import Kernels.SpeculativeTree.Confined

/-! # The prediction limit and arbitrary metadata examined before final's first meeting -/
namespace Lachesis.SpeculativeTree.Last.Raw
open Front Flow Warp Chunk.Raw
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    {H : History S programs n calls} {t : S.Thread}

def location (x : Batch) (t : S.Thread) (r : Nat) : Regs :=
  [(10,x.rows),(15,t.2.2.val),(27,r)]

private def clear (t : S.Thread) (r : Record) :=
  Local t r ∧ ∀ l o a, ¬MeetR r l o a

private theorem clean {r : Record}
    (h : (∀ a : Access Location Empty .thread, .acc a ∈ r.own.flatten → ¬ a.op.writes) ∧
      ∀ st ∈ r.own, ∀ l o a, .meet l o a ∉ st) : clear t r := by
  refine ⟨fun a ha hw => (h.1 a ha hw).elim,?_⟩
  intro l o a hm
  obtain ⟨st,hs,hx⟩ := hm.mem
  exact h.2 st hs _ _ _ hx

private theorem read_clear {r : Record} (hr : History.Arbitrary r) : clear t r := by
  apply clean
  cases hr <;> simp [Op.writes]

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem head (ht : t.1.val%3 = 2) (P : H.Prefix t (fun _ => True)) :
    (∀ j < 28, clear t (P.recd j)) ∧
    (P.state 28).pc = 26 ∧ ∃ r, Knows (P.state 28) (location (calls (t.1.val/3)) t r) := by
  let x := calls (t.1.val/3)
  let b := t.2.1.val
  let u := t.2.2.val
  have h := H.final_text (t:=t) ht
  have p := H.final_entry (t:=t) (T:=P.toTrack) P.start (fun _ _ => trivial) ht
  rw [History.entryStep,ite_eq_right (by omega)] at p
  have p := p.alu (ns:=[x.ptr .valid]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[x.ptr .sums]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[x.ptr .metadata]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.one (out:=⟨[[.asyncWait .grid]],[]⟩) h rfl rfl (fun _ _ => rfl)
  have p := p.alu (ns:=[b]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[u]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu h rfl rfl rfl rfl rfl rfl
  have p := p.alu h rfl rfl rfl rfl rfl rfl
  have p := p.alu h rfl rfl rfl rfl rfl rfl
  obtain ⟨_,_,p,h₀⟩ := History.arbitrary p h rfl rfl rfl
  have p := p.alu h rfl rfl rfl rfl rfl rfl
  have p := p.alu h rfl rfl rfl rfl rfl rfl
  have p := p.alu h rfl rfl rfl rfl rfl rfl
  obtain ⟨_,_,p,h₁⟩ := History.arbitrary p h rfl rfl rfl
  have p := p.alu h rfl rfl rfl rfl rfl rfl
  have p := p.alu h rfl rfl rfl rfl rfl rfl
  have p := p.alu h rfl rfl rfl rfl rfl rfl
  obtain ⟨r,_,p,h₂⟩ := History.arbitrary p h rfl rfl rfl
  refine ⟨?_,p.here.pc,r,(p.keep (location x t r) ⟨rfl,rfl,rfl,trivial⟩).here.kn⟩
  intro j hj
  rcases (p.path.at_step (Nat.zero_le j) hj).2 with eq|mem
  · rw [eq]; apply clean; simp
  simp only [List.mem_append,List.mem_singleton,Prod.mk.injEq] at mem
  rcases mem with (((mem|⟨_,eq⟩)|⟨_,eq⟩)|⟨_,eq⟩)|⟨_,eq⟩
  · rcases List.mem_append.mp mem with m|m
    · split at m
      · cases m
      have e := (Prod.mk.inj (List.mem_singleton.mp m)).2
      rw [e]; apply clean; simp [startWait]
    obtain ⟨_,_,e⟩ := List.mem_map.mp m
    rw [← (Prod.mk.inj e).2]; apply clean; simp [argumentRead,Op.writes]
  · rw [eq]; apply clean; simp
  · rw [eq]; exact read_clear h₀
  · rw [eq]; exact read_clear h₁
  · rw [eq]; exact read_clear h₂

theorem initial (ht : t.1.val%3 = 2) {e : H.E} {i k y r}
    (he : H.X.ev e = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r) :
    Local t r ∨ ∃ (s z : State) (v : Nat), s.pc = 26 ∧ Knows s (location (calls (t.1.val/3)) t v) ∧
       28 ≤ i ∧ Issues (S.prog.env t) s ((H.runs t).drop 28) z := by
  obtain ⟨P⟩ := H.of_issued t (fun _ => True)
  obtain ⟨cl,pc,w,kn⟩ := head ht P
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  have cut : i < P.cut ∨ 28 ≤ P.cut := by
    by_contra! bad
    have hx := List.getElem?_eq_getElem (bad.1.trans_lt hi)
    apply P.short _ hx
    refine ⟨supplied_before he bad.1 hx,?_,trivial⟩
    intro l o a eq
    obtain ⟨l',o',a',hit⟩ := at_cut P (hx.trans (congrArg some eq))
      (l:=l) (o:=o) (a:=a) ⟨0,0,rfl⟩
    exact (cl _ bad.2).2 _ _ _ hit
  by_cases h : i < 28
  · rw [← Option.some.inj ((P.agree _ (by omega)).symm.trans hr)]
    exact .inl (cl _ h).1
  obtain ⟨z,run⟩ := issues_at_cut P (i:=28) (by omega)
  exact .inr ⟨_,z,w,pc,kn,by omega,run⟩
end Lachesis.SpeculativeTree.Last.Raw
