import Kernels.FA4SplitContext.W15Mailbox

/-! # Address classification for W15's mailbox read

The prologue and scans read parameters, meeting locations, counters
or array bytes. The only read of payload data is the request at 2392.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare Tile
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f : Launched} {t : S.Thread}
  {x : Entry Location} {pc b j n : Nat} {fp : List Location}

private def Away (x : Entry Location) : Prop :=
  ∀ m r, x.shape m r → ∀ y, Ev.acc y ∈ r.own.flatten → y.op.reads →
    ∀ c l, l ∈ Tile.shared c 2384 16 → l ∉ y.fp

private theorem parameter {v w i} {κ : Fin S.launches.length} {a : Var} :
    Away (Prepare.read pc (Dispatch.paramBytes (S:=S) κ a i w) v) := by
  rintro _ _ ⟨_,rfl⟩ y mem _ x l hl
  simp at mem
  subst y
  obtain ⟨_,_,rfl⟩ := shared_byte hl
  simp [Dispatch.paramBytes]

private theorem argument {v w i j} {κ : Fin S.launches.length} {a : Var} :
    Away (Prepare.twins pc (Dispatch.paramBytes (S:=S) κ a i 4)
      (Dispatch.paramBytes (S:=S) κ a j 4) v w) := by
  rintro _ _ ⟨_,_,rfl⟩ y mem _ x l hl
  obtain ⟨_,_,rfl⟩ := shared_byte hl
  simp at mem
  rcases mem with rfl|rfl <;> simp [Dispatch.paramBytes]


private theorem data {l : Location} {k : KLaunch} {x b : Nat} {a : Buffer}
    (hl : l ∈ Tile.shared x 2384 16) : l ∉ words c k a b := by
  obtain ⟨_,_,rfl⟩ := shared_byte hl
  intro mem
  obtain ⟨l,here,eq⟩ := List.mem_map.mp mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp here
  simp only [arrayLoc] at eq
  cases h : k.allocLoc 1 (c.base a + (4*b+i)) with
  | none => rw [h] at eq; cases eq
  | some l =>
    obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap h
    rw [h] at eq
    cases eq

private theorem load {a : Buffer} {v : Nat} {k : KLaunch} :
    Away (Prepare.read pc (words c k a b) v) := by
  rintro _ _ ⟨_,rfl⟩ y mem _ x l hl
  simp at mem
  subst y
  exact data hl

private theorem Away.exchange {v} : Away (Prepare.exchange (S.prog.env t) pc v) := by
  rintro _ _ ⟨_,_,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,Tile.shared,meetEv,History.meet]

private theorem Away.barrier : Away (Prepare.barrier (S.prog.env t) pc) := by
  rintro _ _ ⟨_,_,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,Tile.shared,meetEv,barEvs,History.meet,History.bar]

private theorem Away.adjust {k x y} :
    Away (Tile.adjust (S.prog.env t) pc (k,.wg x y)) := by
  rintro _ _ ⟨_,_,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,Tile.shared,meetEv,History.meet]

private theorem Away.init : Away (initFence pc) := by
  rintro _ _ rfl
  simp

private theorem Away.observe {parity} {cta o : Nat} (le : o ≤ 2376) :
    Away (Tile.observe pc (Tile.shared cta o 8) parity) := by
  rintro _ _ ⟨_,_,rfl⟩ a h
  simp at h
  rcases h with rfl|rfl
  all_goals
    intro _ z l hl hit
    obtain ⟨k,hk,rfl⟩ := shared_byte hl
    obtain ⟨j,hj,eq⟩ := shared_byte (show _ ∈ Tile.shared cta o 8 from hit)
    simp at eq
    omega

private theorem Away.leave : Away Tile.leave := by
  rintro _ _ rfl
  simp

private theorem Away.start : Away Tile.start := by
  rintro _ _ rfl
  simp

set_option maxHeartbeats 1000000 in
private theorem clear_opening (hx : x ∈ Tile.opening c t) : Away x := by
  simp only [Tile.opening,Tile.arguments,Tile.prologue,List.mem_cons,List.mem_append,
    List.not_mem_nil,or_false] at hx
  repeat' first
    | have eq : x = _ := hx; subst x; first
      | exact parameter | exact argument | exact Away.start | exact Away.exchange
      | exact Away.barrier | exact Away.adjust | exact Away.init
    | rcases hx with hx|hx

private theorem clear_loads {r b} (hx : x ∈ Tile.loads (S.prog.env t) (words c p.ℓ) r c b) :
    Away x := by
  unfold Tile.loads at hx
  rcases List.mem_append.mp hx with h|h
  · unfold fetch at h
    split at h <;> simp at h
    subst x; exact load
  rcases List.mem_cons.mp h with rfl|h
  · exact Away.exchange
  unfold requestCount at h
  split at h <;> simp at h
  subst x; exact load

private theorem clear_rounds {step v} (hx : x ∈ Tile.rounds (S.prog.env t) pc step v) :
    Away x := by
  simp only [Tile.rounds,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Away.exchange

private theorem clear_initial
    (hx : x ∈ initScan (S.prog.env t) c (words c p.ℓ) (Tile.params t)) : Away x := by
  simp only [initScan,List.mem_cons,List.mem_append] at hx
  rcases hx with rfl|h|rfl|h
  · exact parameter
  · exact clear_loads h
  · exact parameter
  exact clear_rounds h

private theorem clear_choices
    (hx : x ∈ Tile.choices (S.prog.env t) c (Tile.params t) b) : Away x := by
  simp only [Tile.choices,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|h|rfl|rfl|rfl <;> first | exact parameter | exact Away.exchange | skip
  unfold Tile.prior at h
  split at h <;> simp at h
  subst x; exact Away.exchange

private theorem clear_finish
    (hx : x ∈ Tile.finishScan (S.prog.env t) c (words c p.ℓ) (Tile.params t) b j) :
    Away x := by
  simp only [Tile.finishScan,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|h|h|rfl
  · exact Away.exchange
  · exact clear_loads h
  · exact clear_rounds h
  exact parameter

private theorem clear_idle (hx : x ∈ Tile.resting c p t) : Away x := by
  simp only [Tile.resting,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|rfl|rfl
  · exact clear_opening h
  · exact clear_initial h
  · exact Away.observe le_rfl
  exact Away.leave


private theorem Away.release {o : Nat} (le : o ≤ 2376) :
    Away (Tile.release pc (Tile.shared n o 8)) := by
  rintro _ _ ⟨_,rfl⟩ y mem _ x l hl hit
  simp at mem
  subst y
  obtain ⟨k,hk,rfl⟩ := shared_byte hl
  obtain ⟨j,hj,eq⟩ := shared_byte (show _ ∈ Tile.shared n o 8 from hit)
  simp at eq
  omega

private theorem clear_live (hx : x ∈ Tile.working c p f t b j) :
    Away x ∨ x = Prepare.read 736 (Tile.shared t.2.1.val 2392 4) c.batch := by
  simp only [Tile.working,Tile.visits,Tile.responses,Tile.send,Tile.back,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|((h|h|h|h)|h) <;> try first
    | exact .inl (clear_opening h)
    | exact .inl (clear_initial h)
    | exact .inl (clear_choices h)
    | exact .inl (clear_finish h)
  · split at h <;> simp at h
    subst x
    left
    rintro _ _ ⟨_,rfl⟩ y mem _ x l hl
    simp at mem
    subst y
    exact data hl
  rcases h with rfl|rfl|h|rfl|rfl|rfl|rfl|rfl
  · exact .inl (Away.observe le_rfl)
  · exact .inl Away.exchange
  · split at h <;> simp at h
    rcases h with rfl|rfl
    · left
      rintro _ _ rfl y mem
      simp at mem
      rcases mem with rfl|rfl|rfl|rfl <;> simp [Op.reads]

    exact .inl (Away.release (by decide))
  · exact .inl (Away.observe (by decide))
  · exact .inr rfl
  · exact .inl (Away.release le_rfl)
  · exact .inl (Away.observe le_rfl)
  exact .inl Away.leave

variable {a : Launched} {H : History c S p f a} {i k : Nat} {e : H.E}
  {l : Location} {access : Access Location Empty .thread}

theorem touching (F : Frame H) (D : Domains H) (G : Setup H)
    (ht : t.1.val = 1) (warp : t.2.2.val/32 = 15)
    (ev : H.X.ev e = .own t (t,i) k (.acc access)) (read_ : access.op.reads)
    (hl : l ∈ Tile.shared b 2384 16) (hit : H.X.In e l) : Reading H b e := by
  obtain ⟨_,_,eq,h⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,hst,he⟩ := Option.bind_eq_some_iff.mp h
  have mem : Ev.acc access ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hst,List.mem_of_getElem? he⟩
  have ne : r ≠ ⟨[],[]⟩ := by rintro rfl; simp at mem
  have bad (x : Entry Location) (m : Nat) (shape : x.shape m r) (away : Away x) : False :=
    away _ _ shape access mem read_ b _ hl (raw ev hl hit)

  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  case inr =>
    obtain ⟨_,run⟩ := H.issued.1 t
    obtain ⟨P⟩ := segment (Tile.issued_idle H ht warp idle) run
    have ok : Exact P := resting F D ht warp P idle
    obtain ⟨_,_,_,hx,shape⟩ := Prepare.mark P hr ne (ok.bound ev)
    exact (bad _ _ shape (clear_idle hx)).elim
  obtain ⟨d,⟨hd,lo,hi⟩,_⟩ := Call.request_of_ticket live
  obtain ⟨j,_,_,P,done⟩ := working F D G ht warp hd lo hi
  have ok : Exact P := done
  obtain ⟨x,m,mark,hx,shape⟩ := Prepare.mark P hr ne (ok.bound ev)
  rcases clear_live hx with h|rfl
  · exact (bad _ _ shape h).elim
  obtain ⟨v,rfl⟩ := shape
  simp at mem
  subst access
  have eq : b = t.2.1.val := by
    have hit := raw ev hl hit
    obtain ⟨_,_,rfl⟩ := shared_byte hl
    obtain ⟨_,_,eq⟩ := shared_byte (show _ ∈ Tile.shared t.2.1.val 2392 4 from hit)
    simp at eq
    exact eq.1
  subst b

  have wait : Tile.observe 735 (Tile.shared t.2.1.val 2368 8) false ∈ Tile.working c p f t d j := by
    simp [Tile.working,Tile.send,Tile.back]
  obtain ⟨n,lt,_,r,ord,hr,shape,_⟩ := earlier mark (order ..) wait (by change 736 < 737; decide)
  obtain ⟨_,vq,rfl⟩ := shape
  obtain ⟨q,hq⟩ := H.earlier ev (m:=n) (n:=1) (j:=0)
    (z:=.acc ⟨Tile.shared t.2.1.val 2368 8,.read (.strong .acquire .cta) (.wait (.parity false)) vq⟩)
    (.inl lt) (by rw [ownAt,hr]; rfl)
  exact ⟨t,i,k,2,v,n,q,vq,ht,rfl,by decide,lt,ev,hq⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.touching

