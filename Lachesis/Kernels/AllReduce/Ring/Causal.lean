import Kernels.AllReduce.Ring.Place

/-! # The local launch orders on slot events -/

namespace Lachesis.AllReduce.History.Slots
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
  {i j r b l k base base' r' b' : Nat} {x y : H.E}

theorem Place.proxy (u : Place H r b l base x) (v : Place H r b k base y)
    (push : k%16 < 8) (lt : l < k) (same : l%8 = k%8) :
    H.X.ProxyPreserved x y := by
  obtain ⟨t,ht,lt'⟩ := u.thread
  obtain ⟨w,hw,lw⟩ := v.thread
  exact H.grid_proxy ht hw (v.grid push) (by omega) (by omega) v.plain
    u.generic v.generic (u.address.trans v.address.symm)

theorem Place.before (u : Place H r b l base x) (v : Place H r' b' k base' y)
    (push : k%16 < 8) (lt : l < k) (same : l%8 = k%8) (wr : H.X.Writes y) :
    H.X.Before x y := by
  obtain ⟨t,ht,lt'⟩ := u.thread
  obtain ⟨w,hw,lw⟩ := v.thread
  exact H.grid_before ht hw (v.grid push) (by omega) (by omega) (.inl (.inl wr))

/-- Every earlier local call has exited, even at an early norm access. -/
theorem Place.done (u : Place H r b l base x) (released : H.Released) {t : S.Thread}
    (lt : t.1.val/16 < l/16) (same : t.1.val%8 = l%8) :
    ∃ q k e, H.X.ev e = .own t q k .exit := by
  obtain ⟨w,hw,lw⟩ := u.thread
  rcases lt_or_ge (l%16) 8 with p|n
  · exact H.grid_exit hw (u.grid p) (by omega) (by omega)
  · exact H.norm_exit released hw (by omega) (by omega) (by omega)

variable (B : H.Slots)

theorem sender (hr : r < 8) (hx : B.send i r b x) (hy : B.send j r b y) (ij : i < j) :
    x ≠ y ∧ H.X.Cause x y := by
  obtain ⟨s,a,l,u,p⟩ := B.post hr hx
  obtain ⟨s',a',l',v,q⟩ := B.post hr hy
  obtain ⟨rfl,rfl⟩ := u.unique H.contract v
  have := u.source
  have rel := p.proxy q (by unfold push; omega) (by unfold push; omega) (by unfold push; omega)
  exact ⟨rel.1,.inl rel⟩

theorem owner (hr : r < 8) (hx : B.clear i r b x) (hy : B.clear j r b y) (ij : i < j) :
    x ≠ y ∧ H.X.Cause x y := by
  have rel := (B.erase hr hx).proxy (B.erase hr hy)
    (by unfold push; omega) (by unfold push; omega) (by unfold push; omega)
  exact ⟨rel.1,.inl rel⟩

theorem read_clear (hr : r < 8) (hx : B.read i r b x) (hy : B.clear j r b y) (ij : i < j) :
    H.X.ProxyPreserved x y := by
  obtain ⟨_,_,l,u,p⟩ := B.poll hr hx
  have loc := u.receiver
  unfold push norm at loc
  exact p.proxy (B.erase hr hy) (by unfold push; omega) (by unfold push; omega) (by unfold push; omega)

theorem clear_read (hr : r < 8) (hx : B.clear i r b x) (hy : B.read j r b y) (ij : i < j) :
    H.X.Cause x y := by
  have p := B.erase hr hx
  obtain ⟨_,_,l,u,q⟩ := B.poll hr hy
  rcases u.receiver with rfl | rfl
  · exact .inl (p.proxy q (by unfold push; omega) (by unfold push; omega) (by unfold push; omega))
  obtain ⟨t,ht,lt⟩ := p.thread
  obtain ⟨w,hw,lw⟩ := q.thread
  unfold push at lt
  unfold norm at lw
  exact .inl (H.norm_proxy B.released ht hw (by omega) (by omega) (by omega)
    q.plain p.generic q.generic)

end Lachesis.AllReduce.History.Slots
