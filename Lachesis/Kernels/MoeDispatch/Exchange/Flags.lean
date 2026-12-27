import Kernels.MoeDispatch.Exchange.Initial
import Kernels.MoeDispatch.Launch.Address

/-!
# Local facts needed about the two flag arrays

Every exchange has one writer per ordered pair of ranks. Combine can
have several readers of that word. A poll here is the blocking read in
the spin step, only when present in the admitted part of the execution.
-/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C)

def mode (i : Nat) : Wr := if i%2 = 0 then .relaxed else .release

structure Flags where
  /-- Exchange, sender, destination, store. -/
  sent : Nat → Nat → Nat → H.E → Prop
  /-- Exchange, sender, destination, successful poll at destination. -/
  poll : Nat → Nat → Nat → H.E → Prop
  posts : ∀ {i s r e}, sent i s r e → ∃ t : S.Thread, ∃ q k, t.1.val = grid i s ∧
    H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r (offset C.capacity i s) 4,
      .write (.strong (mode i) .sys) (tag C.before i)⟩)
  polls : ∀ {i s r e}, poll i s r e → ∃ t : S.Thread, ∃ q k v, t.1.val = grid i r ∧
    H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r (offset C.capacity i s) 4,
      .read (.strong .relaxed .sys) (.wait (.cmp .ne 32 true (tag C.before i) true)) v⟩)
  writes : ∀ {i s r e l}, s < 8 → r < 8 → l ∈ globalBytes r (offset C.capacity i s) 4 →
    H.X.Writes e → ¬H.X.IsInit e → H.X.In e l → ∃ j, j%2 = i%2 ∧ sent j s r e
  once : ∀ {i s r x y}, sent i s r x → sent i s r y → x = y
  finished : ∀ {i s r}, i/2 < C.count → s < 8 → r < 8 →
    (∀ t : S.Thread, t.1.val = grid i r → ∃ q k e, H.X.ev e = .own t q k .exit) →
    ∃ e, poll i s r e

namespace Flags
variable {H} (F : Flags H) {i j s r : Nat} {w e : H.E}

theorem post (hw : F.sent i s r w) :
    H.X.Writes w ∧ ¬H.X.IsInit w ∧ H.X.wv w = .num (tag C.before i) := by
  obtain ⟨_,_,_,_,ev⟩ := F.posts hw
  simp [Writes, IsInit, wv, acc?, ev, Op.writes]

theorem read (he : F.poll i s r e) : H.X.Reads e ∧ ¬H.X.Writes e := by
  obtain ⟨_,_,_,_,_,ev⟩ := F.polls he
  simp [Reads, Writes, acc?, ev, Op.reads, Op.writes]

theorem value (he : F.poll i s r e) {x : Nat} (hx : x < 2^32) (rv : H.X.rv e = .num x) :
    x = tag C.before i := by
  obtain ⟨_,_,_,_,_,ev⟩ := F.polls he
  exact answered H.ok ev hx (tag_lt _ _) rv

theorem post_fp (hr : r < 8) (hw : F.sent i s r w) :
    H.X.fp w = globalBytes r (offset C.capacity i s) 4 := by
  obtain ⟨t,_,_,_,ev⟩ := F.posts hw
  exact H.heap_own ev (H.buffers_at t.1 hr).memory

theorem poll_fp (hr : r < 8) (he : F.poll i s r e) :
    H.X.fp e = globalBytes r (offset C.capacity i s) 4 := by
  obtain ⟨t,_,_,_,_,ev⟩ := F.polls he
  exact H.heap_own ev (H.buffers_at t.1 hr).memory

/-- Two system operations at this word are mutually strong. In the
single-thread case both name allocation r of the very same launch. -/
theorem strong (hr : r < 8) (hw : F.sent j s r w) (he : F.poll i s r e)
    (par : j%2 = i%2) : H.X.MorallyStrong w e := by
  obtain ⟨t,_,_,_,a⟩ := F.posts hw
  obtain ⟨u,_,_,_,_,b⟩ := F.polls he
  have sw : H.X.scope? w = some .sys := by simp [scope?,acc?,a,Op.scope?]
  have se : H.X.scope? e = some .sys := by simp [scope?,acc?,b,Op.scope?]
  refine ⟨.inr ⟨by simp [ScopeIncludes,sw],by simp [ScopeIncludes,se]⟩,
    by rw [proxy,proxy,a,b],fun _ _ => ⟨?_,?_⟩⟩
  · intro l
    rw [In,In,F.post_fp hr hw,F.poll_fp hr he,same par]
  · by_cases eq : H.X.thOf w = H.X.thOf e
    · have : t = u := by simpa [thOf,a,b] using eq
      subst t
      left
      rw [address_own a,address_own b,same par]
      rfl
    exact .inr ⟨eq,sw,se⟩

end Flags
end Lachesis.Dispatch.Exchange
