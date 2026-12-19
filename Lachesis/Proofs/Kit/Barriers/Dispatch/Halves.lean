import Proofs.Kit.Barriers.Dispatch.Mailbox
import Proofs.Kit.Barriers.Exchange.Words
import Proofs.Kit.Round

/-! # Reading both halves of an issued cancellation response -/

namespace Lachesis.Flow.Barriers.Mailbox

open Front Prog

variable {Q E : Type} {s : Description Q} {d : KDecoded} {ℓ : KLaunch} {finish : Q}
  {v : String} {z : Mailbox} {win : Nat → Nat → Fin 32}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {rs : List (StepOut Loc)}
  {x : Tape ((ℓ.prog d).env t) rs} {i l u : Nat} {a : Src Nat}
  {issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {w j : E} {r : Nat}

/-- The two events of a completed vector load, usable in an execution
whose records extend the tape or in a restriction containing the load. -/
theorem pair_reads (h : Blocks s d ℓ v finish)
    (scan : z.Scanned (s.crew.memberAt (ℓ := ℓ) win t).inp.base x)
    (lt : i < rs.length)
    (line : d.body[(x.st i).pc]? = some (none,.ld .weak (.sp .shared) 8 [l,u] a))
    (present : ∀ (k : Nat) o, (rs[i]?).bind (fun r => (r.own[0]?).bind (·[k]?)) = some o →
      ∃ y, G.ev y = .own t (t,i) 0 o) :
    ∃ p q lo hi, x.st (i+1) = (((x.st i).set l lo).set u hi).adv ∧
      span v t.1 z.offset 16 = G.fp p ++ G.fp q ∧
      (∀ y ∈ [p,q], G.Reads y ∧ ¬G.IsInit y ∧ (G.fp y).length = 8 ∧
        ∃ b c, G.ev y = .own t (t,i) 0 (.acc ⟨span v t.1 b 8,.read .weak .ret c⟩)) ∧
      Loaded 8 (G.rv p) lo ∧ Loaded 8 (G.rv q) hi := by
  obtain ⟨left,right,lo,hi,ll,lh,record,step⟩ := Mailbox.load h scan lt line rfl
  obtain ⟨p,hp⟩ := present 0 (.acc ⟨span v t.1 z.offset 8,.read .weak .ret left⟩)
    (by rw [record]; rfl)
  obtain ⟨q,hq⟩ := present 1 (.acc ⟨span v t.1 (z.offset+8) 8,.read .weak .ret right⟩)
    (by rw [record]; rfl)
  have read {y b c} (ev : G.ev y = .own t (t,i) 0
      (.acc ⟨span v t.1 b 8,.read .weak .ret c⟩)) :
      G.Reads y ∧ ¬G.IsInit y ∧ (G.fp y).length = 8 ∧
        ∃ b c, G.ev y = .own t (t,i) 0 (.acc ⟨span v t.1 b 8,.read .weak .ret c⟩) :=
    ⟨by simp [Exec.Reads,Exec.acc?,ev,Op.reads],Exec.not_init_own ev,
      by simp [Exec.fp,Ev.fp,span,ev],b,c,ev⟩
  refine ⟨p,q,lo,hi,step,?_,?_,?_,?_⟩
  · simp only [Exec.fp,hp,hq,Ev.fp]
    exact Mailbox.split ..
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact read hp
    obtain rfl := List.mem_singleton.mp hy
    exact read hq
  · rw [Exec.rv,Exec.acc?,hp]
    exact ll
  rw [Exec.rv,Exec.acc?,hq]
  exact lh

theorem halves (h : Blocks s d ℓ v finish)
    (scan : z.Scanned (s.crew.memberAt (ℓ := ℓ) win t).inp.base x)
    (sub : rs <+: issued t) (he : (ℓ.prog d).Executes issued G) (adm : G.Admitted)
    (lt : i < rs.length)
    (line : d.body[(x.st i).pc]? = some (none,.ld .weak (.sp .shared) 8 [l,u] a))
    (ev : G.ev w = .unit j ⟨span v t.1 z.offset 16,.write .weak r⟩) (bound : r < 2^128)
    (order : ∀ {y b c}, G.ev y = .own t (t,i) 0 (.acc ⟨span v t.1 b 8,.read .weak .ret c⟩) →
      G.Cause w y ∧ ∀ {e p}, G.Writes e → ¬G.IsInit e → G.In e p →
        p ∈ span v t.1 z.offset 16 → e ≠ w → G.Cause e w ∨ G.Cause y e) :
    x.st (i+1) = (((x.st i).set l (bits r 0 64)).set u (bits r 64 64)).adv := by
  obtain ⟨_,eq⟩ := sub
  obtain ⟨p,q,lo,hi,step,fp,reads,ll,lh⟩ := pair_reads (G := G) h scan lt line (by
    intro k o hit
    apply he.own_event (j := k)
    rwa [ownAt,← eq,List.getElem?_append_left lt])
  have written : G.fp w = span v t.1 z.offset 16 := by rw [Exec.fp,ev]
  have width : ∀ p ∈ G.fp w, (G.space p).bits = 8 := by
    rw [written]
    intro b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    rw [he.space]
    rfl
  have wr : G.Writes w := by simp [Exec.Writes,Exec.acc?,ev,Op.writes]
  have nw : ¬G.IsInit w := by rintro ⟨_,_,z⟩; cases ev.symm.trans z
  have value : G.wv w = .num r := by rw [Exec.wv,Exec.acc?,ev]
  have elem : ∀ y ∈ [p,q], G.Reads y ∧ ¬G.IsInit y ∧
      (G.fp y).length = 8 ∧ ∀ b, G.In y b → G.rf w b y := by
    intro y hy
    obtain ⟨rd,ny,len,_,_,load⟩ := reads y hy
    refine ⟨rd,ny,len,?_⟩
    intro b yb
    have mem : b ∈ span v t.1 z.offset 16 := by
      rw [fp,List.mem_append]
      rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl yb
      obtain rfl := List.mem_singleton.mp hy
      exact .inr yb
    have wb : G.In w b := by rwa [Exec.In,written]
    have ne : w ≠ y := by rintro rfl; cases ev.symm.trans load
    have nc : ¬G.IsNc y := by simp [Exec.IsNc,load]
    obtain ⟨before,others⟩ := order load
    obtain ⟨e,rf⟩ := adm.wf.rf_total _ _ rd yb
    have same : e = w := by
      refine Exec.rf_last adm wr wb nw before ny nc ne ?_ rf
      intro b write touch diff
      by_cases init : G.IsInit b
      · exact .inl init
      exact .inr (others write init touch mem diff)
    exact same ▸ rf
  obtain ⟨_,low,high⟩ := adm.loaded_pair (k := 8) value bound (written.trans fp) width elem ll lh
  rw [step,low,high]

end Lachesis.Flow.Barriers.Mailbox
