import Kernels.MoeDispatch.Exchange.Announce
import Kernels.MoeDispatch.Launch.Stall

/-! # The only pending step before combine's first CTA meeting -/

namespace Lachesis.Dispatch.Combine
open Front Exec Exchange

variable {S : Launches} {C : Calls} {σ : Stall S C}
    {t : S.Thread} {allow : Record → Prop} {P : σ.H.Prefix t allow}
    {i k l r n x u : Nat} {b : σ.E} {y : Ev Location} {a : Record}

private theorem single {z} (ev : σ.X.ev b = .own t (t,i) k y)
    (pending : σ.X.WaitsAt σ.D b)
    (hit : ((a.own[k]?).bind (·[l]?)) = some y)
    (eq : a = ⟨[[z]],[]⟩) : (some z).any (fun x => match x with
      | .acc p => p.2.blocks | _ => false) = true := by
  subst a
  cases l <;> cases k <;> simp at hit
  subst y
  have active := pending.2.1
  cases z <;> simp [blocks,acc?,ev] at active ⊢
  exact active

private theorem locate {f c s}
    (ev : σ.X.ev b = .own t (t,i) k y) (pending : σ.X.WaitsAt σ.D b)
    (hit : ((a.own[k]?).bind (·[l]?)) = some y)
    (mem : (i,a) ∈ admission t.1.val ++ grid (S:=S) t.1 (entry t.1.val) ++
      announce (S:=S) t.1 C r x u (entry t.1.val+14) f c s) :
    u < 8 ∧ i = pollStart x u (entry t.1.val+14)+8 ∧ k = 1 ∧
      y = .acc ⟨heapBytes t.1.val r (At.combine C.capacity u) 4,
        .read (.strong .relaxed .sys) (.wait (.cmp .ne 32 true (reply f c 0) true)) (s.own 1)⟩ := by
  have small {z : Ev Location} (eq : a = ⟨[[z]],[]⟩) := single ev pending hit eq
  rcases List.mem_append.mp mem with m|m
  · rcases List.mem_append.mp m with m|m
    · unfold admission at m
      split at m
      · contradiction
      · have bad := small (Prod.mk.inj (List.mem_singleton.mp m)).2
        cases bad
    simp only [grid,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
    rcases m with h|h|h|h|h|h <;> have bad := small h.2 <;> cases bad
  unfold announce at m
  split at m
  · simp only [List.mem_append] at m
    rcases m with ((h|h)|h)|h
    · simp only [phaseRead,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
      rcases h with h|h <;> have bad := small h.2 <;> cases bad
    · split at h
      · simp only [signal,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
        rcases h with h|h|h <;> have bad := small h.2 <;> cases bad
      contradiction
    · split at h
      · rename_i hu
        simp only [poll,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
        rcases h with h|⟨eq,rfl⟩
        · have bad := small h.2
          cases bad
        cases l <;> rcases k with _|_|k <;> simp [spin] at hit
        · subst y
          have active := pending.2.1
          simp [blocks,acc?,ev,Op.blocks] at active
        exact ⟨hu,eq,rfl,hit.symm⟩
      contradiction
    · have bad := small (Prod.mk.inj (List.mem_singleton.mp h)).2
      cases bad
  contradiction

theorem Prelude.pending (p : Prelude P r n x u)
    (ev : σ.X.ev b = .own t (t,i) k y) (pending : σ.X.WaitsAt σ.D b)
    (seen : i < P.cut) (lt : i < barAt x u (entry t.1.val+14)) :
    u < 8 ∧ i = pollStart x u (entry t.1.val+14)+8 ∧ k = 1 ∧
      y = .acc ⟨heapBytes t.1.val r (At.combine C.capacity u) 4,
        .read (.strong .relaxed .sys) (.wait (.cmp .ne 32 true (reply p.f p.c 0) true)) (p.s.own 1)⟩ := by
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨m,l,eq,_,hx⟩ := Prog.own_name hn ev
  obtain rfl : i = m := (Prod.mk.inj eq).2
  have agree : (σ.runs t)[i]? = some (P.recd i) := P.agree _ seen
  rw [ownAt,agree,Option.bind_some] at hx
  rcases (p.front.path.at_step (Nat.zero_le i) lt).2 with silent|act
  · simp [silent] at hx
  exact locate ev pending hx act

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Prelude.pending
