import Kernels.FA4SplitContext.CombineFirst
import Kernels.FA4SplitContext.CombineRange
import Kernels.FA4SplitContext.CombineLocalSites
import Kernels.FA4SplitContext.CombineWriter

/-! # A write after either block arrival, even in a bad continuation -/
namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l m b pc u off : Nat} {z : State}
  {r : Record} {R : Replies} {w : H.E}
  {P : Path H t (Combine.trace t c p a b R) z 790}

theorem Writer.after (W : Writer H w u off t i r) (ht : t.1.val = 2)
    (hr : (H.runs t)[i]? = some r)
    (bar : (Combine.trace t c p a b R)[j]? = some (barrier (S.prog.env t) pc))
    (site : pc = 243 ∨ pc = 323) (lower : 23 ≤ j)
    (pos : j < P.done.length) (late : P.along.pos j < i) :
    (pc < 299 ∧ addr u off ∈ logBytes t ∧ ∃ k d, H.X.ev w = .own t (t,i) k (.acc d) ∧ d.fp = logBytes t) ∨
    (pc < 304 ∧ addr u off ∈ indexBytes t) ∨ ∃ n, addr u off ∈ stage t n := by
  obtain ⟨e,k,y,ev⟩ := W.seen
  have start := started P ht (by omega) ev ((P.along.strict (by omega : 20 < j)).trans late)
  obtain ⟨_,_,sent⟩ := arrival_of ht pos bar
  obtain ⟨s,z,held,past,st⟩ := after_barrier H ht start
    (lower.trans (P.along.strict.id_le _)) site sent late hr
  have wr := writes H ht held (by omega) st
  cases W with
  | own event mem write hit =>
    rcases wr.1 _ mem write _ _ hit with ⟨hp,hb⟩|⟨hp,hb⟩
    · exact .inl ⟨by omega,by rw [hb] at hit; exact hit,_,_,event,hb⟩
    exact .inr (.inl ⟨by omega,hb ▸ hit⟩)
  | unit _ _ mem write hit =>
    obtain ⟨n,h,_⟩ := wr.2 _ mem write
    exact .inr (.inr ⟨n,h ▸ hit⟩)

theorem Writer.at_bar (W : Writer H w u off t i r) {m}
    (shape : (barrier (S.prog.env t) pc).shape m r) : False := by
  obtain ⟨_,_,_,_,shape⟩ := shape
  rcases shape with rfl|⟨rfl,_⟩
  · cases W with
    | own _ mem wr hit =>
      simp [syncEvs,meetEv,barEvs] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> simp [Op.writes,addr,History.meet,History.bar] at wr hit
    | unit _ _ mem => simp at mem
  · cases W with
    | own _ mem => simp [StepOut.fail,meetEv] at mem
    | unit _ _ mem => simp [StepOut.fail] at mem

theorem Writer.position (W : Writer H w u off t i r) (A : Active c t b)
    (hr : (H.runs t)[i]? = some r)
    (checked : Checked P (firstBar t c p a b + 1)) :
    (Point P i (CScan.front t c p a b).length ∧ addr u off ∈ localBytes t (4*slot t.2.2.val) 4) ∨
    (firstBar t c p a b < P.done.length ∧ P.along.pos (firstBar t c p a b) < i ∧
      addr u off ∈ logBytes t ∧ ∃ k d, H.X.ev w = .own t (t,i) k (.acc d) ∧ d.fp = logBytes t) ∨
    addr u off ∈ indexBytes t ∨ ∃ n, addr u off ∈ stage t n := by
  have final (lt : firstBar t c p a b < P.done.length)
      (past : P.along.pos (firstBar t c p a b) < i) :
      (firstBar t c p a b < P.done.length ∧ P.along.pos (firstBar t c p a b) < i ∧
        addr u off ∈ logBytes t ∧ ∃ k d, H.X.ev w = .own t (t,i) k (.acc d) ∧ d.fp = logBytes t) ∨
      addr u off ∈ indexBytes t ∨ ∃ n, addr u off ∈ stage t n := by
    rcases W.after A.third hr first_index (.inl rfl) (first_size ..) lt past with
      ⟨_,hit,at_⟩|⟨_,hit⟩|ring
    · exact .inl ⟨lt,past,hit,at_⟩
    · exact .inr (.inl hit)
    exact .inr (.inr ring)
  rcases le_or_gt i P.pre.length with le|later
  · obtain ⟨j,x,pt,_⟩ := at_point P le hr W.event
    rcases Nat.lt_trichotomy j (firstBar t c p a b) with lt|rfl|gt
    · rcases pre_arrival pt lt hr with cold|⟨rfl,shape⟩
      · exact .inr (.inr (.inr (W.cold cold)))
      left
      refine ⟨pt,?_⟩
      unfold initialLog logs at shape
      split at shape
      · obtain ⟨_,eq⟩ := shape
        exact (W.copy eq).1
      exact (W.single shape).1
    · exact (W.at_bar (pt.shape first_index hr)).elim
    have v := pt.through le_rfl
    exact .inr (final (by have := v.1; omega) (v.2 _ gt))
  obtain ⟨_,_,_,ev⟩ := W.seen
  have len : firstBar t c p a b < P.done.length := checked.later ev later
  obtain ⟨_,_,small,_⟩ := action P (List.getElem?_eq_getElem len)
  exact .inr (final len (small.trans later))

end Lachesis.FA4SplitContext.Combine.Shared
