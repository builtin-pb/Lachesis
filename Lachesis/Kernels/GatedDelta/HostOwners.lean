import Kernels.GatedDelta.HostWrites

/-! # Which writes can supply one result byte -/

namespace Lachesis.GatedDelta
open Front

variable {E : Type} {k : KLaunch} {d : KDecoded}
  {X : Exec (ids (Thread k) Nat Nat Loc) E}

private theorem apart (s : Setup k d) {x y : Arr}
    (hx : x ∈ [Arr.out,.pool,.work]) (hne : x ≠ y) {l : Loc}
    (h1 : ∃ i < x.size k, k.allocLoc 1 (x.addr k + i) = some l)
    (h2 : ∃ j < y.size k, k.allocLoc 1 (y.addr k + j) = some l) : False := by
  obtain ⟨i,hi,h1⟩ := h1
  obtain ⟨j,hj,h2⟩ := h2
  have := KLaunch.allocLoc_inj h1 h2
  rcases s.host.apart x hx y hne with h | h <;> omega

theorem Setup.pool_byte (s : Setup k d) {b h e q : Nat} {l : Loc}
    (hb : b < B k) (hh : h < 32) (he : e < 128) (hq : q < 64)
    (hl : l ∈ gl k (stateAt k (writeSlot k b) h e (2*q)) 8) :
    ∃ j < Arr.pool.size k, k.allocLoc 1 (Arr.pool.addr k + j) = some l := by
  obtain ⟨y,hy,hl⟩ := mem_gl hl
  have := pair_bounds (k := k) (slot := writeSlot k b) hh he hq
  have := Setup.state_bounds (s.host.indices b hb).1
  exact ⟨stateAt k (writeSlot k b) h e (2*q) + y - Arr.pool.addr k,by omega,
    by rwa [Nat.add_sub_of_le (by omega)]⟩

theorem Setup.work_byte (s : Setup k d) {c j : Nat} {l : Loc}
    (hc : c < k.nctas) (hj : j < 4) (hl : l ∈ gl k (work k c j) 128) :
    ∃ i < Arr.work.size k, k.allocLoc 1 (Arr.work.addr k + i) = some l := by
  obtain ⟨y,hy,hl⟩ := mem_gl hl
  have := s.work_bounds hc hj
  exact ⟨work k c j + y - Arr.work.addr k,by omega,by rwa [Nat.add_sub_of_le (by omega)]⟩

namespace Writes
variable (W : Writes k X) (s : Setup k d)
  {b h t u e q : Nat} {w : E} {l : Loc}
include s

theorem only_send (hb : b < B k) (hh : h < 32) (hu : u < 2)
    (hl : l ∈ tileGlobal k 3 (start k (b+1)) h (start k b + 64*t) u)
    (hw : X.Writes w) (hi : ¬X.IsInit w) (hin : X.In w l) (hg : X.space l = .global) :
    ∃ i r o c, W.send b h t u w i r o c := by
  have h1 := s.tile_within (s.start_le (b := b+1) hb) hh hu hl
  rcases W.all _ _ hw hi hin hg with ⟨b',h',t',u',i,r,o,c,hs⟩ | ⟨b',h',e,q,v,hs⟩ | ⟨c,hc,j,hj,hs⟩
  · obtain ⟨hb',hh',hu',-⟩ := W.sent hs
    rw [Exec.In, (W.send_event hs).2.2.1] at hin
    obtain ⟨rfl,rfl,rfl,rfl⟩ := s.out_overlap hb hh hu hb' hh' hu' hl hin
    exact ⟨i,r,o,c,hs⟩
  · obtain ⟨hb',hh',he,hq,-⟩ := W.saved hs
    rw [Exec.In, (W.save_event hs).2.2.1] at hin
    exact (apart s (x := .out) (y := .pool) (by decide) (by decide) h1 (s.pool_byte hb' hh' he hq hin)).elim
  · exact (apart s (x := .out) (y := .work) (by decide) (by decide) h1 (s.work_byte hc hj hs)).elim

theorem only_save (hb : b < B k) (hh : h < 32) (he : e < 128) (hq : q < 64)
    (hl : l ∈ gl k (stateAt k (writeSlot k b) h e (2*q)) 8)
    (hw : X.Writes w) (hi : ¬X.IsInit w) (hin : X.In w l) (hg : X.space l = .global) :
    ∃ v, W.save b h e q w v := by
  have h1 := s.pool_byte hb hh he hq hl
  rcases W.all _ _ hw hi hin hg with ⟨b',h',t,u,i,r,o,c,hs⟩ | ⟨b',h',e',q',v,hs⟩ | ⟨c,hc,j,hj,hs⟩
  · obtain ⟨hb',hh',hu,-⟩ := W.sent hs
    rw [Exec.In, (W.send_event hs).2.2.1] at hin
    have h2 := s.tile_within (s.start_le (b := b'+1) hb') hh' hu hin
    exact (apart s (x := .pool) (y := .out) (by decide) (by decide) h1 h2).elim
  · obtain ⟨hb',hh',he',hq',-⟩ := W.saved hs
    rw [Exec.In, (W.save_event hs).2.2.1] at hin
    obtain ⟨rfl,rfl,rfl,rfl⟩ := s.pair_inj hb hh he hq hb' hh' he' hq' hl hin
    exact ⟨v,hs⟩
  · exact (apart s (x := .pool) (y := .work) (by decide) (by decide) h1 (s.work_byte hc hj hs)).elim

end Writes
end Lachesis.GatedDelta
