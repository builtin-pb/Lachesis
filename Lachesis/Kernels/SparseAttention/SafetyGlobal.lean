import Kernels.SparseAttention.PhaseUpdate
import Kernels.SparseAttention.SafetyRecord
import Kernels.SparseAttention.StartPath

/-! # Global data and parameters

The input arrays and parameters have no launch writers. The output
arrays have no launch readers, with at most one store per byte. This
also covers unmapped names and offsets beyond the buffers. -/

namespace Lachesis.SparseAttention.History
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {l : Loc} {e w : H.E}

private theorem grid_space (H : History k d) (byte : l.ByteAt none) :
    H.X.space l = .global ∨ H.X.space l = .param := by
  rw [H.graph.space]
  change d.V.spaceOf l = _ ∨ d.V.spaceOf l = _
  cases l <;> simp [Vars.spaceOf] at byte ⊢
  subst_vars
  simp only [Vars.spaceOf]
  split <;> simp

private theorem initial_grid (he : (k.prog d).Executes H.runs H.X)
    (byte : l.ByteAt none) (init : H.X.IsInit w) (hit : H.X.In w l) :
    (H.X.wv w).obj = false := by
  obtain ⟨l',v,hv⟩ := init
  simp only [In,Exec.fp,hv,List.mem_singleton] at hit
  subst l'
  rw [wv,hv,he.initial_value hv]
  change (k.init d l).obj = false
  cases l <;> simp only [Loc.ByteAt] at byte <;> try contradiction
  · subst_vars
    simp only [KLaunch.init,Loc.init]
    split
    · rfl
    · split <;> rfl
  · simp only [KLaunch.init,Loc.init]
    split <;> rfl

private theorem written_grid (byte : l.ByteAt none)
    (hw : H.X.Writes w) (nw : ¬H.X.IsInit w) (hl : H.X.In w l) :
    H.X.space l = .global ∧ ∃ i j, l = .heap i j := by
  obtain ⟨_,_,_,_,loc⟩ := output H.started hw nw hl byte
  obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte loc
  exact ⟨by rw [H.graph.space]; rfl,_,_,rfl⟩

private theorem from_grid (he : (k.prog d).Executes H.runs H.X) (byte : l.ByteAt none)
    (rd : H.X.Reads e) (hit : H.X.In e l) (hw : H.X.Writes w) (hl : H.X.In w l) :
    H.X.IsInit w := by
  rcases (Safety.read he rd.not_init rd hit byte).2 with ⟨b,kind,x,lo,hi,rfl⟩|⟨_,rfl⟩
  · exact inputs H.started b kind _ ⟨lo,hi⟩ w hw hl
  · by_contra nw
    obtain ⟨_,_,_,eq⟩ := written_grid byte hw nw hl
    cases eq

private theorem ordinary_grid (he : (k.prog d).Executes H.runs H.X)
    (byte : l.ByteAt none) (ni : ¬H.X.IsInit e) (hm : H.X.IsMemOp e)
    (hit : H.X.In e l) : H.X.Data e := by
  rcases hm with rd|wr
  · exact (Safety.read he ni rd hit byte).1
  · exact (writer H.started wr ni hit (written_grid byte wr ni hit).1).ordinary

theorem global_phase (he : (k.prog d).Executes H.runs H.X)
    (byte : l.ByteAt none) (ni : ¬H.X.IsInit e) (hit : H.X.In e l) : ¬H.X.mbUpdate e := by
  intro upd
  obtain ⟨rd,_,obj⟩ := H.updating upd
  exact Bool.false_ne_true ((ordinary_grid he byte ni (.inl rd) hit).1.symm.trans obj)

theorem global_safe (he : (k.prog d).Executes H.runs H.X) (byte : l.ByteAt none) :
    Secure H l ((k.prog d).Complete H.runs) := by
  have space := grid_space H byte
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b ne hw hm ni ni' hl hl' _
    rcases hm with rd|wr
    · exact (ni (from_grid he byte rd hl' hw hl)).elim
    · exact (ne (one_writer he H.started (written_grid byte hw ni hl).1 hw wr ni ni' hl hl')).elim
  · intro r w _ rf
    obtain ⟨hw,rd,hl,hit⟩ := H.ok.wf.rf_wf _ _ _ rf
    exact ⟨initial_grid he byte (from_grid he byte rd hit hw hl) hl,by
      intro h; rcases space with a|a <;> simp [a] at h⟩
  · intro nums e ni hm hit op hx
    obtain ⟨obj,_,valid⟩ := ordinary_grid he byte ni hm hit
    exact valid _ hx (fun rd => nums rd obj)
  · intro a b co _ obj wb nb ha hb
    by_cases init : H.X.IsInit a
    · rw [initial_grid he byte init ha] at obj
      cases obj
    have eq := one_writer he H.started (written_grid byte wb.1 nb hb).1
      (H.ok.wf.co_wf _ _ co).1 wb.1 init nb ha hb
    cases eq
    exact H.ok.wf.co_irrefl _ co
  · intro _ e ni hm hit strong
    exact ((ordinary_grid he byte ni hm hit).2.1 strong).elim
  · intro _ e remote
    have bad := remote.2.2.1
    rcases space with a|a <;> simp [a] at bad
  · intro nums _ a wa na ha _
    have writer := writer H.started wa na ha (written_grid byte wa na ha).1
    obtain ⟨_,eq⟩ := writer.number he nums
    rw [eq]; rfl

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.global_safe
