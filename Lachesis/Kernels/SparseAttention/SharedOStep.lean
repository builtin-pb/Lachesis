import Kernels.SparseAttention.SharedOTrack
import Kernels.SparseAttention.NamedClock

/-! # Advancing the record counts and fence witnesses -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Named

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j : Nat} {s z : Frame} {c : Cursor} {r : Rec} {rs : List Rec}
    {a b : Sends} {tick : Option MbOp}

private theorem unique {P : Rec → Prop} (hr : rs[i]? = some r) (seen : Seen rs i P) : P r := by
  obtain ⟨_,h,p⟩ := seen
  cases h.symm.trans hr
  exact p

theorem Closed.next (hr : rs[i]? = some r)
    (how : Proxy r ∨ Closed rs i ∧ ¬Chunk r) : Closed rs (i+1) := by
  intro j hj seen
  rcases how with proxy | ⟨old,off⟩
  · have ne : j ≠ i := by
      rintro rfl
      have h := unique hr seen
      unfold Proxy at proxy; simp [Chunk,proxy] at h
    exact ⟨i,by omega,Nat.lt_succ_self _,r,hr,proxy⟩
  · obtain ⟨f,l,u,h⟩ := old j (lt_of_le_of_ne (by omega) (by
      rintro rfl; exact off (unique hr seen))) seen
    exact ⟨f,l,by omega,h⟩

def Delivers (a b : Sends) (r : Rec) :=
  b = .live ∨ ¬Bulk r ∧ (a = b ∨ b = .committed ∧ Commit r ∨
    a = .committed ∧ b = .drained ∧ Drain r)

theorem Sent.next (h : Sent rs i a) (hr : rs[i]? = some r) (rule : Delivers a b r) :
    Sent rs (i+1) b := by
  intro ne j hj seen
  obtain ⟨off,how⟩ := rule.resolve_left ne
  have lt : j < i := by
    refine lt_of_le_of_ne (by omega) ?_
    rintro rfl; exact off (unique hr seen)
  rcases how with rfl|⟨rfl,com⟩|⟨rfl,rfl,out⟩
  · obtain ⟨m,l,u,v,rest⟩ := h ne j lt seen
    refine ⟨m,l,by omega,v,fun e => ?_⟩
    obtain ⟨n,l',u',v'⟩ := rest e
    exact ⟨n,l',by omega,v'⟩
  · exact ⟨i,lt,Nat.lt_succ_self _,⟨_,hr,com⟩,nofun⟩
  · obtain ⟨m,l,u,v,_⟩ := h nofun j lt seen
    exact ⟨m,l,by omega,v,fun _ => ⟨i,u,Nat.lt_succ_self _,_,hr,out⟩⟩

def Opens (s z : Frame) (tick : Option MbOp) (r : Rec) : Prop :=
  match z.window with
  | .none => True
  | .wait b => tick = some (pvMark b) ∨
      (s.window = .wait b ∧ tick = none ∧ Cursor.isStore r = false)
  | .openAt b y0 n => tick = none ∧ ¬Door r ∧
      (s.window = .wait b ∧ s.y = y0 ∧ n = 0 ∧ Proxy r ∧ Cursor.isStore r = false ∨
       ∃ m, s.window = .openAt b y0 m ∧ n = m+(Cursor.isStore r).toNat)

theorem Holds.next (h : Holds H t i c s) (hr : (H.runs t)[i]? = some r)
    (rule : Opens s z tick r) : Opened (H.runs t) t.1 (i+1) (c.step tick r) z.window := by
  have o := h.window
  unfold Opens at rule
  cases w : z.window <;> rw [w] at rule
  · trivial
  · rcases rule with rfl|⟨eq,rfl,no⟩
    · exact ⟨rfl,rfl⟩
    · rw [eq] at o
      simpa only [Opened,Cursor.step,no,Bool.toNat_false,Nat.add_zero] using o
  · obtain ⟨rfl,off,y⟩ := rule
    rcases y with ⟨eq,rfl,rfl,f,no⟩|⟨m,eq,rfl⟩
    · rw [eq] at o
      obtain ⟨mark,count⟩ := o
      refine ⟨mark,by simp [Cursor.step,count,no],i,Nat.lt_succ_self _,⟨_,hr,f⟩,h.full,?_⟩
      intro j lo hi x
      obtain rfl : j = i := by omega
      exact off (unique hr x)
    · rw [eq] at o
      obtain ⟨mark,count,f,fi,proxy,turn,clear⟩ := o
      refine ⟨mark,by simp only [Cursor.step,count],f,by omega,proxy,turn,?_⟩
      intro j lo hi x
      rcases Nat.eq_or_lt_of_le (show j ≤ i by omega) with rfl|lt
      · exact off (unique hr x)
      · exact clear j lo lt x

def Quiet (t : Thread k) (r : Rec) :=
  ∀ b u v, ¬Mark t.1 b r u v

theorem carry
    (pair : ∀ i, (H.runs t)[i]? = some r →
      turn (H.runs t) t.1 (Soft.sync (wp t)) i = s.x →
      turn (H.runs t) t.1 (Soft.sync (wp t)) (i+1) = z.x)
    (full : ∀ i, (H.runs t)[i]? = some r →
      turn (H.runs t) t.1 .all i = s.y →
      turn (H.runs t) t.1 .all (i+1) = z.y)
    (out : z.clear = true → Proxy r ∨ s.clear = true ∧ ¬Chunk r)
    (send : Delivers s.sends z.sends r) (win : Opens s z tick r) :
    Step H t s z tick r := by
  intro i c h hr
  exact ⟨pair i hr h.pair,full i hr h.full,
    fun e => Closed.next hr ((out e).imp_right fun g => ⟨h.close g.1,g.2⟩),
    h.sent.next hr send,h.next hr win⟩

theorem idle (off : Quiet t r) (small : ¬Chunk r) (one : ¬Bulk r)
    (win : Opens s s tick r) : Step H t s s tick r :=
  carry (fun _ hr h => (no_turn hr (off _)).trans h)
    (fun _ hr h => (no_turn hr (off _)).trans h) (fun e => .inr ⟨e,small⟩)
    (.inr ⟨one,.inl rfl⟩) win

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.idle
