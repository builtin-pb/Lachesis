import Kernels.SparseAttention.MemoryBands

/-! # The shared reads of the matrix issuer -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Layout

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {r p I i j u g c z n s m b : Nat} {e : H.E} {R : Rec}
    {S : Cursor} {tick : Option MbOp} {op : AsyncOp}

theorem rowsLocal {f : Nat → Nat → Nat → Nat} : LocalBytes c (rows16 c n f) := by
  intro l h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,rfl⟩

private theorem read {ls : List Loc} {v : Val} {x : H.E}
    {a : Access Loc H.E .unit} (elem : H.X.ev e = .unit x a)
    (same : CLC.renamed (H := H) a ⟨ls,.read .weak (.feed .src) v⟩) :
    H.X.ev e = .unit x ⟨ls,.read .weak (.feed .src) v⟩ := by
  obtain ⟨_,_,_,_,h⟩ := same
  rcases a with ⟨fp,o⟩
  cases o <;> simp [Op.mapR] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  exact elem

theorem cp (a : Actual H e t n R (queryPos p i) tick) (hit : H.X.In e (sm c z))
    (hw : Issuer t) (v : Visit k t.1 0 0 (tasks k H.runs t.1) r p I)
    (hi : i < 18) (form : Effect none R (Tree.cp t.1 ((I+1)%3) i .done)) :
    Sample H c z e t n r p I (8*I+1) (queryTime I i) (queryPos p i) (.tcCp true) := by
  have old := form
  obtain ⟨_,_,_,_,rfl⟩ := form
  obtain ⟨_,_,mem⟩ := a.occurs.member a.recd hit (a.occurs.issued rfl)
  rcases mem.piece.copy old with ⟨bank,rfl,rfl⟩|⟨rect,_⟩
  · obtain rfl := (keys_byte hi bank).1
    refine ⟨⟨rfl,v,hit⟩,hw,copy hi bank,a.prior,a.enter,?_⟩
    obtain ⟨x,hx,ex⟩ := (mem.fromIssue rfl).head
    cases a.occurs with
    | own h _ => rw [Exec.issueOf,h] at ex;cases ex
    | unit h _ hz same =>
      rw [Exec.issueOf,h] at ex
      cases ex
      obtain ⟨st,hs,hz⟩ := Option.bind_eq_some_iff.mp hz
      obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hs)
      rcases List.mem_cons.mp (List.mem_of_getElem? hz) with rfl|tail
      · exact ⟨_,_,_,hx,read h same,rowsLocal⟩
      · obtain rfl := List.mem_singleton.mp tail
        rw [Exec.In,Exec.fp,h] at hit
        dsimp only at hit
        rw [same.fp.1] at hit
        exact (no_rectangle hit).elim
  · exact (no_rectangle rect).elim

theorem qk (a : Actual H e t n R (scorePos (I+j) i) tick) (hit : H.X.In e (sm c z))
    (hw : Issuer t) (v : Visit k t.1 0 0 (tasks k H.runs t.1) r p I)
    (hj : j < tiles k r) (hi : i < 18)
    (hs : s = (I+j)%3 ∨ (s = 0 ∧ i < 2))
    (form : Effect none R (Tree.qk t.1 s i .done)) :
    Sample H c z e t n r p I (8*(I+j)+3) (scoreTime (I+j) i) (scorePos (I+j) i)
      (.mma 400 (64,128) true) := by
  obtain ⟨_,_,_,_,rfl⟩ := form
  obtain ⟨_,_,mem⟩ := a.occurs.member a.recd hit (a.occurs.issued rfl)
  rcases mem.piece.product with ⟨rect,_⟩|⟨bank,rfl,rfl⟩|⟨dst,_⟩|⟨dst,_⟩
  · exact (no_rectangle rect).elim
  · obtain ⟨rfl,reg⟩ := key_band (by omega) hi bank
    refine ⟨⟨rfl,v,hit⟩,hw,.key hj hi ?_,a.prior,a.enter,?_⟩
    · rcases hs with rfl|⟨rfl,_⟩
      · exact reg
      · exact .inr (reg.resolve_left (by omega))
    obtain ⟨x,hx,ex⟩ := (mem.fromIssue rfl).head
    cases a.occurs with
    | own h _ => rw [Exec.issueOf,h] at ex;cases ex
    | unit h _ hz same =>
      rw [Exec.issueOf,h] at ex
      cases ex
      obtain ⟨st,hs,hz⟩ := Option.bind_eq_some_iff.mp hz
      obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hs)
      rcases List.mem_append.mp (List.mem_of_getElem? hz) with old|new
      · obtain ⟨⟨⟨fp,op⟩,l⟩,hmem,rfl⟩ := List.mem_map.mp old
        have hf := List.fst_mem_of_mem_zipIdx hmem
        rw [Exec.In,Exec.fp,h] at hit
        dsimp only at hit
        rw [same.fp.1] at hit
        rcases List.mem_cons.mp hf with h1|hf
        · cases h1; exact (no_rectangle hit).elim
        rcases List.mem_cons.mp hf with h2|hf
        · cases h2; exact ⟨_,_,_,hx,read h same,rowsLocal⟩
        split at hf
        · cases List.mem_singleton.mp hf; exact (no_dst hit).elim
        · contradiction
      · obtain rfl := List.mem_singleton.mp new
        rw [Exec.In,Exec.fp,h] at hit
        dsimp only at hit
        rw [same.fp.1] at hit
        exact (no_dst hit).elim
  · exact (no_dst dst).elim
  · exact (no_dst dst).elim

theorem pv (a : Actual H e t n R (block 229552 (I+j+1) (2*i+u)) tick)
    (hit : H.X.In e (sm c z)) (hz : z < 204800)
    (hw : Issuer t) (v : Visit k t.1 0 0 (tasks k H.runs t.1) r p I)
    (hj : j < tiles k r) (hu : u < 2) (hi : i < 4)
    (form : Effect none R (Tree.pv t.1 ((I+j)%3) u i (j != 0 || i != 0) .done)) :
    Sample H c z e t n r p I (8*(I+j)+3) (Job.pv k ⟨r,p,I⟩ j)
      (block 229552 (I+j+1) (2*i+u)) (.mma (128*u) (64,256) true) := by
  have old := form
  obtain ⟨_,_,_,_,rfl⟩ := form
  obtain ⟨_,_,mem⟩ := a.occurs.member a.recd hit (a.occurs.issued rfl)
  rcases mem.piece.product with ⟨prob,_⟩|⟨bank,rfl,rfl⟩|⟨dst,_⟩|⟨dst,_⟩
  · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp prob
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,h⟩ := List.mem_map.mp h
    have := (sm_eq h).2
    simp only [Layout.p] at this;omega
  · obtain rfl := (value_byte hi hu bank).1
    exact ⟨⟨rfl,v,hit⟩,hw,value hj hu hi bank,a.prior,a.enter,
      (Publication.source a.occurs a.recd old (mem.fromIssue rfl)).event⟩
  · exact (no_dst dst).elim
  · exact (no_dst dst).elim

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.qk
