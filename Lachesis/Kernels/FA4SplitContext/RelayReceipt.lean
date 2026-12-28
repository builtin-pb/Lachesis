import Kernels.FA4SplitContext.RelayPlan

/-! # Reading a stop packet after the first full wait -/
namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {b n pc j : Nat} {z : State}
  {es xs : List (Entry Location)}
  (F : Frame H) (D : Domains H) (G : Setup H) (ht : t.1.val = 1)
include F D G ht in
theorem after_full (P : Combine.Path H t xs z n) (live : t.2.1.val < c.tickets c.batch)
    (pref : es <+: xs) (len : es.length ≤ P.done.length)
    (wait : Tile.observe pc (Tile.shared t.2.1.val 2368 8) false ∈ es)
    (slot : j < 4) {e : H.E} {v : Val}
    (ev : H.X.ev e = .own t (t,P.pre.length) 0
      (.acc ⟨Tile.shared t.2.1.val (2384+4*j) 4,.read .weak .ret v⟩)) :
    v = .num (value c j) := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp wait
  obtain ⟨tail,eq⟩ := pref
  have lt := (List.getElem?_eq_some_iff.mp hk).1
  have done := congrArg (fun l => l[k]?) (eq.trans P.script_eq)
  simp only [List.getElem?_append_left lt,List.getElem?_append_left (lt.trans_le len),hk] at done
  obtain ⟨_,hr,lt',⟨_,vq,rfl⟩,_⟩ := action P done.symm
  obtain ⟨q,hq⟩ := H.earlier ev (n:=1) (j:=0)
    (z:=.acc ⟨Tile.shared t.2.1.val 2368 8,.read (.strong .acquire .cta) (.wait (.parity false)) vq⟩)
    (.inl lt') (by rw [ownAt,hr]; rfl)
  exact message F D G ht live slot ev hq lt'

namespace Relay

def rest (x batch : Nat) := [read 359 (Tile.shared x 2392 4) batch,
  Tile.release 362 (Tile.shared x 2376 8),Tile.leave]

theorem split :
    Tile.Relay.active c p f t b = listening c p f t b ++ rest t.2.1.val c.batch := by
  simp only [Tile.Relay.active, listening, List.append_assoc]; rfl

include F D ht

theorem resting (warp : t.2.2.val/32=13)
    (ended : c.tickets c.batch ≤ t.2.1.val)
    (P : Combine.Path H t (Tile.Relay.setup c p f t ++ [Tile.leave]) z 160)
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    P.post = [] := by
  refine complete F P ht trivial ((initial F D ht (b:=0)).append .leave) ?_ vis
  intro u hu ux uw
  obtain ⟨z,run⟩ := H.issued.1 u
  have sim := Tile.Relay.idle_warp H hu (uw.trans warp) (ux.symm ▸ ended)
  exact ⟨_,_,_,_,⟨[],List.append_nil _⟩,trivial,(initial F D hu).append .leave,segment sim run⟩

include G in
theorem live (warp : t.2.2.val/32=13)
    (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (b+1))
    (P : Combine.Path H t (Tile.Relay.active c p f t b) z 199)
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    P.post = [] := by
  have family : Paths H t.2.1.val (t.2.2.val/32) (plan c b) (16+(if b=0 then 0 else 1)) := by
    intro u hu ux uw
    obtain ⟨z,run⟩ := H.issued.1 u
    have sim := Tile.Relay.active_warp H hu (uw.trans warp) hb (by omega) (by omega)
    exact ⟨_,_,_,_,⟨_,split.symm⟩,trivial,hear F D hu,segment sim run⟩
  by_contra post
  have len := past F P ht trivial ⟨_,split.symm⟩ (hear F D ht) family post vis
  obtain ⟨y,r,hx,hr,shape,bad⟩ := P.cut post
  simp only [split,List.getElem?_append_right len] at hx
  have mem := List.mem_of_getElem? hx
  simp only [rest,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> try exact (bad trivial).elim
  obtain ⟨v,rfl⟩ := shape
  obtain ⟨e,ev⟩ := vis _ hr (k:=0) (j:=0) rfl
  apply bad
  have eq := after_full F D G ht P (hi.trans_le (c.tickets_mono hb))
    ⟨_,split.symm⟩ len (pc:=358) (by simp [listening]) (j:=2) (by decide) ev
  rw [eq]
  rfl

end Relay
end Lachesis.FA4SplitContext.W15
#print axioms Lachesis.FA4SplitContext.W15.Relay.live
