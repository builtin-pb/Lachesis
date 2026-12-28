import Kernels.SpeculativeTree.GlobalSafe

namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls}
  {t u : S.Thread} {a : Tensor} {i j m z : Nat} {e f w : H.E} {l : Location}

private theorem one_step {z' y}
    (st : H.Stored e t j a i z) (st' : H.Stored f t j a i z')
    (rec : (H.runs t)[j]? = some ⟨[[y]],[]⟩) : H.X.SameWrite e f := by
  have one {d : H.E} {b} (hd : H.Stored d t j a i b) :
      Ev.acc (L:=Location) ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
        (calls (t.1.val/3)) t a (a.width*i) a.width,.write .weak b⟩ = y := by
    obtain ⟨k,r,h,info⟩ := H.own hd
    obtain rfl : j = k := (Prod.mk.inj h).2
    cases r <;> simp [ownAt,rec] at info
    exact info.symm
  have eq : z = z' := by simpa using (one st).trans (one st').symm
  subst z'
  have we := st.writer
  have wf := st'.writer
  unfold Stored at st st'
  have no : H.X.WriteOnly e := ⟨we,by simp [Reads,acc?,st,Op.reads]⟩
  have no' : H.X.WriteOnly f := ⟨wf,by simp [Reads,acc?,st',Op.reads]⟩
  exact ⟨no,no',by rw [fp_own st,fp_own st'],by simp [wv,acc?,st,st'],by simp [wv,acc?,st]⟩

theorem global_no_race (H : History S programs n calls)
    (rd : H.Readers) (wr : H.Writers) (ready : H.Ready)
    (hg : H.X.space l = .global) : ¬H.X.RaceAt l := by
  rintro ⟨e,f,we,mem,ne,nf,le,lf,_,_,ef,fe,same⟩
  rcases mem with read | wf
  · obtain ⟨t,q,k,v,a,i,m,hf,hi,hp,hm,sep,_⟩ := H.word_read rd wr ready read lf hg
    obtain ⟨u,_,_,_,can,hj,_,he⟩ := H.overlap_word hf hi hm we ne ⟨_,lf,le⟩
    obtain ⟨_,_,_,st,_⟩ := wr he hj we
    rcases Nat.lt_trichotomy u.1.val t.1.val with h|h|h
    · exact ef (H.after_grid h st.thread hf hi hp hm (.inr ⟨_,rfl⟩))
    · exact sep (h ▸ can)
    · exact fe (H.after_grid h (by rw [thOf,hf]) st hj (hp.trans_le hm) le_rfl (.inl ⟨_,rfl⟩))
  obtain ⟨t,_,_,_,a,i,_,hi,he⟩ := H.writer we ne ⟨_,le,hg⟩
  obtain ⟨u,_,_,_,_,hj,_,hf⟩ := H.overlap_word he hi le_rfl wf nf ⟨_,le,lf⟩
  have hp : 0 < a.width := by cases a <;> decide
  obtain ⟨lhs,j,v,st,y,r⟩ := wr he hi we
  obtain ⟨rhs,k,z,st',_⟩ := wr hf hj wf
  rcases Nat.lt_trichotomy t.1.val u.1.val with h|h|h
  · exact ef (H.after_grid h st.thread st' hj hp le_rfl (.inl ⟨_,rfl⟩))
  · rw [h] at lhs
    have coords := Prod.mk.inj (lhs.trans rhs.symm)
    obtain rfl := AllReduce.thread_ext h coords.1 coords.2
    rcases Nat.lt_trichotomy j k with h|rfl|h
    · exact ef (st.before st' h)
    · exact same (one_step st st' r)
    · exact fe (st'.before st h)
  · exact fe (H.after_grid h st'.thread st hi hp le_rfl (.inl ⟨_,rfl⟩))

end Lachesis.SpeculativeTree.History
