import Kernels.MoeDispatch.Exchange.Stage
import Kernels.MoeDispatch.Exchange.Flags

/-! # Race freedom and initialized reads at phase and flag words -/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    {l : Option Nat × Loc} {e w : H.E} {r s i j : Nat}

/-- A restart word has an initialized number on every byte, including
the first spin test which does not carry the subsequent synchronization. -/
theorem initialized {v off}
    (start : AllReduce.Starts S r off 4 v) (hl : l ∈ globalBytes r off 4)
    (init : H.X.IsInit e) (hit : H.X.In e l) : ∃ n, H.X.wv e = .num n := by
  obtain ⟨a,ha,rfl⟩ := AllReduce.globalBytes.mem.mp hl
  obtain ⟨z,x,ev⟩ := init
  rw [In,fp,ev] at hit
  obtain rfl := List.mem_singleton.mp hit
  exact ⟨_,by rw [wv,ev,H.graph.initial_value ev,AllReduce.globalBytes.start_byte start ha]⟩

/-- Both components of a spin read the same word. No comparison outcome
or knowledge of the phase is needed here. -/
def Test (H : History S C) (r off : Nat) (e : H.E) : Prop :=
  ∃ t : S.Thread, ∃ q k result v,
    H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r off 4,.read (.strong .relaxed .sys) result v⟩)

theorem Flags.safe (F : Flags H) (hs : s < 8) (hr : r < 8)
    (hl : l ∈ globalBytes r (offset C.capacity i s) 4)
    (reads : ∀ {e}, H.X.Reads e → ¬H.X.IsInit e → H.X.In e l → Test H r (offset C.capacity i s) e) :
    ¬H.X.RaceAt l ∧ H.X.FedAt l := by
  constructor
  · rintro ⟨w,e,ww,mem,ni,ne,wl,el,_,weak,_⟩
    obtain ⟨j,par,hw⟩ := F.writes hs hr hl ww ni wl
    obtain ⟨t,_,_,_,a⟩ := F.posts hw
    rw [same par] at a
    have desc : ∃ u : S.Thread, ∃ q k op,
        H.X.ev e = .own u q k (.acc ⟨heapBytes u.1.val r (offset C.capacity i s) 4,op⟩) ∧
        H.X.scope? e = some .sys ∧ H.X.proxy e = .generic := by
      rcases mem with rd|wr
      · obtain ⟨u,_,_,_,_,ev⟩ := reads rd ne el
        exact ⟨u,_,_,_,ev,by simp [scope?,acc?,ev,Op.scope?],proxy_own ev⟩
      obtain ⟨m,ep,he⟩ := F.writes hs hr hl wr ne el
      obtain ⟨u,_,_,_,ev⟩ := F.posts he
      rw [same ep] at ev
      exact ⟨u,_,_,_,ev,by simp [scope?,acc?,ev,Op.scope?],proxy_own ev⟩
    obtain ⟨u,_,_,_,b,se,pe⟩ := desc
    have sw : H.X.scope? w = some .sys := by simp [scope?,acc?,a,Op.scope?]
    refine weak (.inl ⟨.inr ⟨by simp [ScopeIncludes,sw],by simp [ScopeIncludes,se]⟩,
      (proxy_own a).trans pe.symm,fun _ _ => ⟨?_,?_⟩⟩)
    · intro z
      rw [In,In,H.heap_own a (H.buffers_at t.1 hr).memory,H.heap_own b (H.buffers_at u.1 hr).memory]
    by_cases eq : H.X.thOf w = H.X.thOf e
    · have : t = u := by simpa [thOf,a,b] using eq
      subst t
      left
      rw [address_own a,address_own b]
      rfl
    exact .inr ⟨eq,sw,se⟩
  intro e w _ _ _ _ wr hit
  by_cases init : H.X.IsInit w
  · refine .inl (initialized (v:=initially C.before i) ?_ hl init hit)
    intro b hb
    rw [show S.init = C.init by rw [H.contract.program]; rfl]
    exact init_byte hr hs hb
  obtain ⟨_,_,hw⟩ := F.writes hs hr hl wr init hit
  exact .inl ⟨_,(F.post hw).2.2⟩

end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.Flags.safe
