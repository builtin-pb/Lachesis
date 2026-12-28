import Kernels.FA4Backward.Main.PulseSite

/-! # Internal barrier protocol on a possibly incomplete execution

For a second use of S, dP or dQ the producer has already passed
an empty wait. For dS the return is split. It takes both the staged
credit and the reports from the exchange to free the buffer. -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

def Needs (p i k : Nat) (test : Nat → Nat → Prop) : Prop :=
  match p with
  | 64 => test 72 i
  | 72 => test 64 (i+1)
  | 80 => test 88 i
  | 88 => test 80 (i+1)
  | 96 | 344 => test 104 i
  | 104 => test (if k = 0 then 336 else 344) (i+1)
  | 336 => test 96 (i+1) ∧ test 352 (i+1)
  | 144 => test 152 i
  | 152 => test 144 (i+1)
  | 352 => test 344 (i+1)
  | _ => True

theorem Needs.map {f g : Nat → Nat → Prop} (h : Needs p i k f)
    (lift : ∀ p m, f p m → g p m) : Needs p i k g := by
  unfold Needs at *
  split at * <;> first
    | exact lift _ _ h
    | exact ⟨lift _ _ h.1,lift _ _ h.2⟩
    | trivial

def Heard (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (a : H.E) (c p i : Nat) :=
  ∃ q, Wait D H pos (.mb c p) i q ∧ H.X.Before q a

def Arr (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (w : Word) (i k : Nat) (a : H.E) : Prop :=
  ∃ t p c, Site D t p c i k ∧ w = .mb c p ∧
    (stamp p c k).here H a t (pos t (sendAt D t p i k)) ∧
    H.X.fp a = w.bytes ∧ Ring.Arrival H.X a ((Word.mode w i).upd k) ∧
    Needs p i k (Heard D H pos a (block t))

namespace Arr

theorem words (h : Arr D H pos w i k a) : ∃ c p, w = .mb c p ∧ p ∈ offsets := by
  obtain ⟨_,_,_,s,eq,_⟩ := h
  exact ⟨_,_,eq,s.port⟩

theorem bytes (h : Arr D H pos w i k a) : H.X.fp a = w.bytes := by
  obtain ⟨_,_,_,_,_,_,fp,_⟩ := h
  exact fp

theorem update (h : Arr D H pos w i k a) :
    Ring.Arrival H.X a ((Word.mode w i).upd k) := by
  obtain ⟨_,_,_,_,_,_,_,u,_⟩ := h
  exact u

theorem bounds (h : Arr D H pos w i k a) : k < (Word.mode w i).slots := by
  obtain ⟨_,_,_,s,rfl,_⟩ := h
  rw [Word.mode_internal s.port]
  exact s.limit

theorem prior (h : Arr D H pos (.mb c p) i k a) :
    Needs p i k (Heard D H pos a (source p c k)) := by
  obtain ⟨_,_,_,s,eq,_,_,_,hw⟩ := h
  obtain ⟨rfl,rfl⟩ := Word.mb.inj eq
  rwa [s.blockEq] at hw

theorem unique (h : Arr D H pos w i k a) (g : Arr D H pos w i k e) : a = e := by
  obtain ⟨t,p,c,x,rfl,n,_⟩ := h
  obtain ⟨u,l,d,y,eq,m,_⟩ := g
  obtain ⟨rfl,rfl⟩ := Word.mb.inj eq
  obtain rfl := x.toSeat.unique y.toSeat
  obtain ⟨name,inj,_,named,_⟩ := H.graph
  exact inj ((n name named).trans (m name named).symm)

theorem seat (h : Arr D H pos w i k a) (g : Arr D H pos w j r a)
    (emb : ∀ ⦃t⦄, Active D t →
      (schedule (Main.actions D) (Main.finish D) t).Embedding H t (Main.actions D t) (pos t)) :
    i = j ∧ k = r := by
  obtain ⟨t,p,c,x,rfl,n,_⟩ := h
  obtain ⟨u,l,d,y,eq,m,_⟩ := g
  obtain ⟨rfl,rfl⟩ := Word.mb.inj eq
  obtain ⟨name,_,_,named,_⟩ := H.graph
  have he := (n name named).symm.trans (m name named)
  obtain ⟨rfl,same⟩ := Stamp.thread he
  obtain rfl := x.toSeat.index y.toSeat he
  have loc := (emb x.active).mono.injective same
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ((x.earlier y lt).ne loc).elim
  · exact ⟨rfl,rfl⟩
  exact ((y.earlier x gt).ne loc.symm).elim

end Arr
end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.Arr.seat
