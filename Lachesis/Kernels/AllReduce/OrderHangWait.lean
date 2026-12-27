import Kernels.AllReduce.OrderHang

/-! # A thread still waiting cannot have exited

The exit is the sole event of the last record. Consequently a blocking event of the same thread would have to precede that exit and be done already. -/

namespace Lachesis.AllReduce.Stall
open Front Exec
variable {S : Launches} {C : Calls} (σ : Stall S C)

theorem waiting {t b} (h : σ.Waiting t b) : ¬σ.Finished t := by
  rintro ⟨q,k,e,he⟩
  obtain ⟨n,rfl,hr,len,rfl,_⟩ := σ.H.exit_pos he
  have recd : (σ.runs t)[n]? = some ⟨[[.exit]],[]⟩ := hr
  change (σ.runs t).length = n+1 at len
  obtain ⟨wait,th⟩ := h
  obtain ⟨u,q,k,x,ev⟩ := blocks_thread wait.2.1
  have eq : u = t := by simpa [thOf,ev] using th
  subst u
  obtain ⟨_,_,_,hn,ro,_⟩ := σ.hx.upTo
  obtain ⟨i,j,rfl,_,hx⟩ := Prog.own_name hn ev
  obtain ⟨_,hi,_⟩ := Option.bind_eq_some_iff.mp hx
  have := (List.getElem?_eq_some_iff.mp hi).1
  by_cases lt : i < n
  · exact wait.1 (σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ e.property
      (Prog.po_own ro ev (σ.hp.own_iff.mp he) (.inl lt)))
  obtain rfl : n = i := by omega
  rw [ownAt,recd] at hx
  cases k <;> cases j <;> simp at hx
  subst x
  have block := wait.2.1
  simp [blocks,acc?,ev] at block

end Lachesis.AllReduce.Stall
