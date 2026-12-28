import Kernels.FA4Backward.Main.LoadReadRaw
import Kernels.FA4Backward.Main.LoadReadBook

/-! # Either arrival of a multicast commit

The two identical issue events have distinct units. The selected unit
determines the physical barrier. The first tcAfter of the warmup is
after the cluster startup and before every commit. -/

namespace Lachesis.Backward.Main.Receipt
open Front Setup Script Exec Load

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {j c p n : Nat} {e o : H.E} {u : Told}
  {arr : Word → Nat → Nat → H.E → Prop} {wait : Word → Nat → H.E → Prop}

theorem committed (hr : (H.runs t)[n]? = some (reported t p u))
    (atEvent : AtIssue H t n e) (obj : H.X.obj e ∨ H.X.blocks e) :
    ∃ r < 2, ∃ o v, H.X.ev o = .own t (t,n) 0 (.issue .commit) ∧
      H.X.ev e = .unit o (.signal (sharedBytes (block t+r) p 8) (.mb 1 0) v) := by
  rcases atEvent.raw hr with ⟨k,j,x,hx,own⟩|⟨o,r,j,x,b,op,hx,own,hb,unit,f,eq⟩
  · cases k with
    | succ k => simp [reported] at hx
    | zero =>
      rcases j with _|_|j
      · cases hx; simp [Exec.obj,acc?,blocks,own] at obj
      · cases hx; simp [Exec.obj,acc?,blocks,own] at obj
      simp [reported] at hx
  have hrank : r < 2 := by
    rcases r with _|_|r
    · decide
    · decide
    simp [reported] at hx
  have zero : j = 0 := by
    cases j with
    | zero => rfl
    | succ j => interval_cases r <;> simp [reported] at hb
  subst j
  have he : x = .issue .commit := by interval_cases r <;> exact (Option.some.inj hx).symm
  subst x
  have signal : b = .signal (sharedBytes (block t+r) p 8) (.mb 1 0) (u.unit r 0) := by
    interval_cases r <;> exact (Option.some.inj hb).symm
  subst b
  cases op <;> simp [Op.mapR,Access.signal] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact ⟨r,hrank,o,_,own,unit⟩

theorem first_fence (hw : warp t = 12) (even : block t%2 = 0)
    (emb : (schedule (Main.actions D) (Main.finish D) t).Embedding H t (Main.actions D t) (pos t))
    (lt : (mmaBook D t).pre.length+2 < j) (present : H.Present t (pos t j)) :
    ∃ f, (Cluster.pair D pos t 0).wait < f ∧ f < pos t j ∧
      (H.runs t)[f]? = some ⟨[[.fence .tcAfter]],[]⟩ := by
  let B := mmaBook D t
  have start : B.baseAt 0 = B.pre.length := by simp [Book.baseAt,Book.page]
  have zero : 0 < B.count := Nat.succ_pos _
  have hit : (B.turn 0)[2]? = some Issuer.after := rfl
  have atAct := (mma_exact D hw even).get zero hit
  rw [start] at atAct
  have before : (prologue D t).length ≤ B.pre.length+2 := by
    simp only [B,mmaBook,lead,List.length_append]
    omega
  obtain ⟨r,m,run,form,_⟩ := emb.prior present (emb.mono lt) atAct
  obtain rfl := form.1.1
  exact ⟨_,Receipt.later emb before,emb.mono lt,run⟩

theorem multicast (h : Active D t) (hw : warp t = 12) (even : block t%2 = 0)
    (emb : (schedule (Main.actions D) (Main.finish D) t).Embedding H t (Main.actions D t) (pos t))
    (lt : (mmaBook D t).pre.length+2 < j)
    (hr : (H.runs t)[pos t j]? = some (reported t p u))
    (atEvent : AtIssue H t (pos t j) e) (obj : H.X.obj e ∨ H.X.blocks e)
    (label : ∀ r < 2, ∀ o v, H.X.ev o = .own t (t,pos t j) 0 (.issue .commit) →
      H.X.ev e = .unit o (.signal (sharedBytes (block t+r) p 8) (.mb 1 0) v) →
        ∃ i k, arr (.mb (block t+r) p) i k e) :
    ∃ c, Receipt D H pos t j e c p arr wait := by
  obtain ⟨r,rank,o,v,own,ev⟩ := committed hr atEvent obj
  have early := first_fence (pos:=pos) hw even emb lt ⟨o,0,_,own⟩
  have placed : H.X.ctaOf e = (1,block t+r) := by
    refine (Load.shared_unit D own ev ?_ ?_).1
    · intro l hl
      obtain ⟨b,_,rfl⟩ := mem_sharedBytes.mp hl
      exact ⟨p+b,rfl⟩
    exact List.ne_nil_of_mem (List.mem_of_getElem? (sharedBytes_get (c:=block t+r) (p:=p)
      (show 0 < 8 by decide)))
  refine ⟨block t+r,h,by omega,(fp_unit ev).trans (Reduction.shared_map S _ _ _),
    (obj_unit ev).trans rfl,?_,.inr ?_,.inl placed,
    ⟨o,0,_,own,.inr (by rw [issueOf,ev]),?_,fun _ => early⟩,
    fun _ => by rw [Writes,acc?,ev]; rfl,fun _ => label r rank o v own ev,?_⟩
  · rw [Exec.Reads,acc?,ev]; rfl
  · rw [scope?,acc?,ev]; rfl
  · obtain ⟨_,lo,up,_⟩ := early
    exact lo.trans up
  simp [blocks,acc?,ev,Access.signal,Op.blocks]

end Lachesis.Backward.Main.Receipt
#print axioms Lachesis.Backward.Main.Receipt.multicast
