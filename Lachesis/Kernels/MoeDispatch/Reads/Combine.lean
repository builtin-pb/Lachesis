import Kernels.MoeDispatch.Reads.Reader

/-! # Reads after the combine grid wait

All addresses before the wait are parameter addresses. The two
per-row maps use the source block and lane. Returned data uses the
compacted rank and the corresponding valid ticket. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Exchange Combine

variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)
    {t : S.Thread} {m b i k : Nat} {e : H.E}

private theorem after_grid {κ : Fin S.launches.length} {r x u start : Nat}
    {f s : Told} {c : Pick} {rc : Record}
    (hm : (i,rc) ∈ announce (S:=S) κ C r x u start f c s) : start ≤ i := by
  have poll' : start ≤ pollStart x u start := by unfold pollStart; split <;> omega
  have acquire : start ≤ acquireAt x u start := by unfold acquireAt; omega
  unfold announce at hm
  split_ifs at hm <;> simp [phaseRead,signal,poll] at hm <;> omega

private theorem past_grid (paths : Plans H) (hc : t.1.val/8%6=5)
    (h : H.Global t i k e) : H.PastGrid e := by
  obtain ⟨x,ev⟩ := h.1
  apply Combines.past_grid (Plans.exchange paths) hc ev
  by_contra! lo
  obtain ⟨_,P,_,al,⟨p⟩⟩ := paths hc
  obtain ⟨rc,hr,hit⟩ := Combine.issued h
  have seen := al.seen ev
  rw [← Option.some.inj ((P.agree _ seen).symm.trans hr)] at hit
  have before : i < barStep (S:=S) t := by
    unfold barStep Combine.barAt acquireAt pollStart
    split_ifs <;> omega
  rcases (p.front.path.at_step (Nat.zero_le _) before).2 with eq|mem
  · rw [eq] at hit; exact hit.silent
  rcases List.mem_append.mp mem with start|send
  · rcases List.mem_append.mp start with ent|args
    · unfold admission at ent
      split at ent
      · contradiction
      rw [(Prod.mk.inj (List.mem_singleton.mp ent)).2] at hit
      exact hit.empty rfl
    simp only [Combine.grid,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at args
    rcases args with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩ <;> rw [e] at hit
    all_goals first | exact hit.scalar hc (by decide) | exact hit.empty rfl
  have := after_grid send
  omega

theorem combine_load (paths : Plans H) (rd : H.X.Reads e) (hit : H.X.In e (byte m b))
    (hk : t.1.val/8%6=5) (g : H.Global t i k e) :
    D.Load m b e (Area.atByte C.capacity m b) := by
  have hr : t.1.val%8 < 8 := by omega
  have cap := H.contract.valid.step _ (H.contract.bound t.1)
  have bound := (cap.2.2.1 _ hr).trans cap.2.1
  have past := past_grid paths hk g
  have act := paths.covers hk g
  have keep := act
  cases act with
  | phase _ _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Nat.zero_add,Area.at_clock hr hy]
    exact .phase hr hy fun U cov =>
      Clock.PhaseRead.other (U.clock cov) rfl (.inr (.inr hk)) ev past
  | poll lane _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Area.at_combine hr lane hy]
    exact .combine hr lane hy rfl ⟨t,_,_,_,_,ev⟩
  | index lane row stage ev | rank lane row stage ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Area.at_map hr (by first | exact .inl rfl | exact .inr rfl) (row.trans_le bound) lane hy]
    subst k
    exact .map hk rfl row lane (by first | exact .inl rfl | exact .inr rfl) hy rfl past ev
  | @pull v q s a w peer ticket vec word _ _ _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev peer hit
    rw [Area.at_returns peer (by omega)]
    refine .returns hk peer (by omega) ?_ g keep
    have lim := (ticket_row hr ticket).1
    have := cap.2.1
    unfold At.size returnRow rowBytes
    omega
  | _ => rename_i ev; simp [Reads,acc?,ev,Op.reads] at rd

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.combine_load
