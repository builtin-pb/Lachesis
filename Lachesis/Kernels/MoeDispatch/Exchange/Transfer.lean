import Kernels.MoeDispatch.Exchange.Sync
import Kernels.MoeDispatch.Launch.Grid

/-!
# From a publication on one device to a later grid on another

The local launch after a receiving grid waits for all its threads, including
every acquire. Its ordinary start carries the observation across aliases.
-/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (F : Flags H)

def Acquired (H : History S C) (e g : H.E) : Prop :=
  ∃ t q k, H.X.ev g = .own t q k (.fence (.thread .acquire .sys)) ∧ H.X.po e g

def Released (H : History S C) (f w : H.E) : Prop :=
  ∃ t q k, H.X.ev f = .own t q k (.fence (.thread .release .sys)) ∧ H.X.po f w

/-- The fence accompanies the store in dispatch, and the receiving
lane acquires before exit in both grids. -/
structure Fences : Prop where
  dispatch : ∀ {j s r w}, F.sent (2*j) s r w → ∃ f, Released H f w
  combine : ∀ {j s r w}, F.sent (2*j+1) s r w → ∃ f t q k,
    H.X.ev f = .own t q k (.fence .aliased) ∧ H.PastGrid f ∧ H.X.po f w
  receive : ∀ {i s r e}, F.poll i s r e →
    (∀ t : S.Thread, t.1.val = grid i r → ∃ q k e, H.X.ev e = .own t q k .exit) →
    ∃ g, Acquired H e g

/-- Dispatch has gathered a particular byte or counter access to its
winning lane's release fence for this peer. -/
def Published (j s r : Nat) (a : H.E) : Prop :=
  ∀ w, F.sent (2*j) s r w → ∃ f, Released H f w ∧ H.X.BaseCause a f

/-- Each receiving block takes the fences onward to its own data reads. -/
def Heard (i s r : Nat) (b : H.E) : Prop :=
  ∃ e g, F.poll i s r e ∧ Acquired H e g ∧ H.X.BasePath g b

variable {F} {i j s r : Nat} {a b w : H.E} {u t : S.Thread}

private theorem following {k l : Nat} (hr : r < 8) (at_ : k = grid i r)
    (rank : l%8 = r) (lt : grid i r < l) :
    k < l ∧ k%8 = l%8 ∧ (k/48 < l/48 ∨ k/8%6 ≤ 2 ∧ l/8%6 ≠ 1) := by
  unfold grid launch at at_ lt
  have kdiv : k/8/6 = k/48 := Nat.div_div_eq_div_mul k 8 6
  have ldiv : l/8/6 = l/48 := Nat.div_div_eq_div_mul l 8 6
  rcases Nat.mod_two_eq_zero_or_one i with h|h <;> omega

theorem po_thread {x y : H.E} (po : H.X.po x y) :
    H.X.thOf x = H.X.thOf y := by
  obtain ⟨_,_,_,_,_,_,_,p,q,_⟩ := po
  simp [thOf,p,q]

namespace Fences
variable (U : Fences F)
include U

theorem transfer (hs : s < 8) (hr : r < 8)
    (hb : H.X.thOf b = some t) (rank : t.1.val%8 = r) (lt : grid i r < t.1.val)
    (plain : H.X.Plain b) (ga : H.X.proxy a = .generic) (gb : H.X.proxy b = .generic)
    (ne : a ≠ b)
    (pass : ∀ w e g, F.sent i s r w → F.poll i s r e → Acquired H e g → H.X.BaseCause a g) :
    H.X.ProxyPreserved a b := by
  have end_ (u : S.Thread) (idx : u.1.val = grid i r) : ∃ q k e, H.X.ev e = .own u q k .exit := by
    obtain ⟨le,eq,prev⟩ := following hr idx rank lt
    exact H.stream_exit hb le eq prev
  have bound := H.contract.bound t.1
  obtain ⟨e,he⟩ := F.finished (i := i) (by unfold grid launch at lt; omega) hs hr end_
  obtain ⟨w,hw,_⟩ := F.answer hs hr he
  obtain ⟨g,hg⟩ := U.receive he end_
  have fire := pass w e g hw he hg
  obtain ⟨u,_,_,_,idx,ev⟩ := F.polls he
  obtain ⟨_,_,_,_,po⟩ := hg
  have gu : H.X.thOf g = some u := (po_thread po).symm.trans (by simp [thOf,ev])
  obtain ⟨le,eq,prev⟩ := following hr idx rank lt
  obtain ⟨v,come,path⟩ := H.stream_come gu hb le eq prev plain
  obtain ⟨f,start,after,leg⟩ := come.first
  have reached := fire.path (.single (after.edge start))
  exact ⟨ne,.inr ⟨f,reached,.inl ga,.inl ⟨gb,
    .inr ⟨v,.inr come.start,along_of leg a,along_of path a⟩⟩⟩⟩

theorem delivered (hs : s < 8) (hr : r < 8) (published : Published F j s r a)
    (hb : H.X.thOf b = some t) (rank : t.1.val%8 = r) (lt : launch j 1 r < t.1.val)
    (plain : H.X.Plain b) (ga : H.X.proxy a = .generic) (gb : H.X.proxy b = .generic)
    (ne : a ≠ b) : H.X.ProxyPreserved a b := by
  refine U.transfer (i := 2*j) hs hr hb rank (by rwa [Exchange.dispatch]) plain ga gb ne ?_
  rintro w e g hw he ⟨_,_,_,hg,recv⟩
  obtain ⟨f,⟨_,_,_,hf,send⟩,path⟩ := published w hw
  exact path.path (F.dispatch_sync hs hr hw he hf send hg recv)

theorem combined (hs : s < 8) (hr : r < 8)
    (hb : H.X.thOf b = some t) (rank : t.1.val%8 = r) (lt : launch j 5 r < t.1.val)
    (plain : H.X.Plain b) (ga : H.X.proxy a = .generic) (gb : H.X.proxy b = .generic)
    (ne : a ≠ b) (pass : ∀ w, F.sent (2*j+1) s r w → H.X.BaseCause a w) :
    H.X.ProxyPreserved a b := by
  refine U.transfer (i := 2*j+1) hs hr hb rank (by rwa [Exchange.combine]) plain ga gb ne ?_
  rintro w e g hw he ⟨_,_,_,hg,recv⟩
  exact (pass w hw).path (F.combine_sync hs hr hw he hg recv)

end Fences
end Lachesis.Dispatch.Exchange
