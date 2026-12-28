import Kernels.SpeculativeTree.GlobalSafe

/-! # Initial inputs and intervening writes to scratch -/
namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {l : Location}

open private initial_byte word_bound from Kernels.SpeculativeTree.BufferInitial in
theorem global_fed (rd : H.Readers) (wr : H.Writers) (ready : H.Ready)
    (hg : H.X.space l = .global) : H.X.FedAt l := by
  intro e w hr ni _ hle hw hlw
  by_cases init : H.X.IsInit w
  swap
  · obtain ⟨_,_,_,_,_,_,_,hi,h⟩ := H.writer hw init ⟨_,hlw,hg⟩
    obtain ⟨_,_,v,st,_⟩ := wr h hi hw
    unfold Stored at st
    exact .inl ⟨v,by simp [wv,acc?,st]⟩
  obtain ⟨t,q,k,v,a,i,m,he,hi,hp,hm,sep,fill⟩ := H.word_read rd wr ready hr hle hg
  have fits : a.width*i + m ≤ (calls (t.1.val/3)).bytes a :=
    (Nat.add_le_add_left hm _).trans (word_bound hi)
  rcases fill with ⟨z,hv⟩|⟨u,f,j,z,st,prev,same⟩
  · left
    obtain ⟨_,b,ev⟩ := init
    rw [In,Exec.fp,ev,List.mem_singleton] at hlw
    subst l
    rw [wv,ev,H.graph.initial_value ev]
    rw [In,fp_own he] at hle
    simp only [Ev.fp,arrayBytes,List.map_map,List.mem_map,List.mem_range,Function.comp_apply] at hle
    obtain ⟨j,hj,rfl⟩ := hle
    refine ⟨_,initial_byte H (κ:=t.1) hv (hj.trans_le hm) ?_⟩
    rw [Batch.addr,Nat.add_assoc]
    exact H.array_loc t.1 a _ (by omega)
  have hlf : H.X.In f l := by
    rw [In,fp_own he] at hle
    rw [In,fp_own st]
    simp only [Ev.fp,arrayBytes,List.map_map,List.mem_map,List.mem_range,Function.comp_apply] at hle ⊢
    obtain ⟨p,hp,rfl⟩ := hle
    refine ⟨p,hp.trans_le hm,?_⟩
    exact (H.byte_eq_iff (κ:=u.1) (ν:=t.1) (a:=a) (b:=a)
      (o:=a.width*i+p) (p:=a.width*i+p) (by rw [same]; omega) (by omega)).mpr
      ⟨rfl,rfl,.inl same⟩
  have ne : f ≠ e := by
    intro eq; subst f
    unfold Stored at st
    simp [Reads,acc?,st,Op.reads] at hr
  exact .inr (.inr ⟨f,st.writer,hlf,H.ok.wf.co_init _ _ init st.writer ⟨_,hlw,hlf⟩
    (fun eq => not_init_own st (eq ▸ init)),ne,H.after_grid prev st.thread he hi hp hm (.inr ⟨_,rfl⟩)⟩)

end Lachesis.SpeculativeTree.History
