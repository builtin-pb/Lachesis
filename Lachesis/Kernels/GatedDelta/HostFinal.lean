import Kernels.GatedDelta.HostOwners
import Kernels.GatedDelta.HostEnds

/-! # From the TMA source and register pair values to Stored -/

namespace Lachesis.GatedDelta
open Front

variable {k : KLaunch} {d : KDecoded}

private theorem same_pos {ls : List Loc} {i j : Nat} {l : Loc} (hn : ls.Nodup)
    (hi : ls[i]? = some l) (hj : ls[j]? = some l) : i = j := by
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 hj
  exact ((List.Nodup.getElem_inj_iff hn).1 e).symm

theorem Setup.sent_byte (s : Setup k d) {b h t u a e y : Nat}
    (hb : b < B k) (hh : h < 32) (hu : u < 2) (ha : a < 64)
    (hr : 64*t+a < rows k b) (he : e < 64) (hy : y < 2) {l : Loc}
    (hl : k.allocLoc 1 (Arr.out.addr k + 2 * ((32 * (start k b + (64*t+a)) + h) * 128 + (64*u+e)) + y) = some l) :
    let G := tileGlobal k 3 (start k (b+1)) h (start k b + 64*t) u
    l ∈ G ∧ ∀ (c o j : Nat), G[j]? = some l →
      (tileShared c o (inside (start k (b+1)) (start k b + 64*t)))[j]? = some (sm c (o + spot a e y)) := by
  have hn := s.start_le (b := b+1) hb
  have hi : (a,e,y) ∈ inside (start k (b+1)) (start k b + 64*t) := by
    rw [mem_inside,mem_idx]; dsimp only; unfold rows at hr; omega
  have hg : hostAt k (gaddr k 3 h (start k b + 64*t) u (a,e,y)) = l := by
    apply Option.some.inj
    rw [← s.tile_at 3 hn hh hu hi, ← hl]
    change k.allocLoc 1 (Arr.out.addr k + 2 * ((32 * (start k b + 64*t + a) + h) * 128 + (64*u+e)) + y) = _
    rw [Nat.add_assoc (start k b)]
  have key (c o) := tile_index (k := k) (j := 3) (h := h) (u := u) hi c o
  simp only [hg] at key
  refine ⟨List.mem_iff_getElem?.2 ⟨_,(key 0 0).choose_spec.1⟩, ?_⟩
  intro c o j hj
  obtain ⟨z,hz,hs⟩ := key c o
  obtain rfl := same_pos (s.tile_nodup 3 _ hn hh hu) hz hj
  exact hs

namespace Writes
variable {E : Type} {runs : Thread k → List Rec} {X : Exec (ids (Thread k) Nat Nat Loc) E}
  (W : Writes k X) (s : Setup k d) (hx : (k.prog d).Executes runs X) (had : X.Admitted)
  {b h : Nat} {O S : Mat}
include s hx had

theorem sent_final (hb : b < B k) (hh : h < 32) (hs : W.SentValue b h O)
    {t u a e : Nat} (ha : a < 64) (hr : 64*t+a < rows k b) (hu : u < 2) (he : e < 64) :
    Final k X (Arr.out.addr k + 2 * ((32 * (start k b + (64*t+a)) + h) * 128 + (64*u+e))) 2
      (O (64*t+a) (64*u+e)) := by
  have hmax := s.rows_end hb
  have hT := s.start_le (b := b+1) hb
  let z := Arr.out.addr k + 2 * ((32 * (start k b + (64*t+a)) + h) * 128 + (64*u+e))
  obtain ⟨hgl,-,hget⟩ := s.gl_get (s.buffer .out) (a := z) (w := 2) (by unfold z; omega)
    (by unfold z; rw [Arr.size]; omega)
  obtain ⟨w,i,r,o,c,hw⟩ := W.sends b hb h hh t (by omega) u hu
  apply word_final hx had hgl (hs hw a ha hr e he).1
  · intro l hl
    obtain ⟨y,hy⟩ := List.mem_iff_getElem?.1 hl
    obtain ⟨hy,hyl⟩ := (hget _ _).1 hy
    obtain ⟨h1,h2,h3,-⟩ := W.send_event hw
    exact ⟨w,h1,h2,by rw [Exec.In,h3]; exact (s.sent_byte hb hh hu ha hr he hy hyl).1⟩
  intro y j l w hy hw hi hj hg
  obtain ⟨hy,hyl⟩ := (hget _ _).1 hy
  obtain ⟨h1,h2⟩ := s.sent_byte hb hh hu ha hr he hy hyl
  obtain ⟨i,r,o,c,hsend⟩ := W.only_send s hb hh hu h1 hw hi (List.mem_of_getElem? hj) hg
  obtain ⟨-,-,hfp,hfr,hval⟩ := W.send_event hsend
  rw [hfp] at hj
  rw [hval]
  exact (hs hsend a ha hr e he).2 y hy j (by rw [hfr]; exact h2 c o j hj)

theorem saved_final (hb : b < B k) (hh : h < 32) (hs : W.SavedValue b h S)
    {e q a : Nat} (he : e < 128) (hq : q < 64) (ha : a < 2) :
    Final k X (stateAt k (writeSlot k b) h e (2*q+a)) 4 (S e (2*q+a)) := by
  have hslot := (s.host.indices b hb).1
  have hbfr := s.state_buffer hslot
  have hp := state_offset (k := k) (slot := writeSlot k b) (d := 2*q+a) hh he (by omega)
  obtain ⟨hgl,-,hget⟩ := s.gl_get hbfr hp.1 hp.2
  have hm := pair_bounds (slot := writeSlot k b) (k := k) hh he hq
  obtain ⟨hpair,-,hpairget⟩ := s.gl_get hbfr hm.1 hm.2
  have place (y : Nat) (l : Loc) (hy : (gl k (stateAt k (writeSlot k b) h e (2*q+a)) 4)[y]? = some l) :
      (gl k (stateAt k (writeSlot k b) h e (2*q)) 8)[4*a+y]? = some l := by
    obtain ⟨hy,hl⟩ := (hget _ _).1 hy
    apply (hpairget _ _).2
    exact ⟨by omega, by rwa [show stateAt k (writeSlot k b) h e (2*q) + (4*a+y) =
      stateAt k (writeSlot k b) h e (2*q+a) + y by unfold stateAt; omega]⟩
  obtain ⟨w,v,hw⟩ := W.saves b hb h hh e he q hq
  apply word_final hx had hgl (by rw [← hs hw a ha]; exact Nat.mod_lt _ (by decide))
  · intro l hl
    obtain ⟨y,hy⟩ := List.mem_iff_getElem?.1 hl
    obtain ⟨h1,h2,h3,-⟩ := W.save_event hw
    exact ⟨w,h1,h2,by rw [Exec.In,h3]; exact List.mem_of_getElem? (place y l hy)⟩
  intro y j l w hy hw hi hj hg
  have hp := place y l hy
  obtain ⟨v,hv⟩ := W.only_save s hb hh he hq (List.mem_of_getElem? hp) hw hi (List.mem_of_getElem? hj) hg
  obtain ⟨-,-,hfp,hval⟩ := W.save_event hv
  rw [hfp] at hj
  rw [hval,part_eight,← hs hv a ha,field_byte _ _ ((hget _ _).1 hy).1,same_pos (bytesAt.distinct hpair) hj hp]

theorem stored (hb : b < B k) (hh : h < 32) (ho : W.SentValue b h O) (hs : W.SavedValue b h S) :
    Stored k X b h O S := by
  constructor
  · intro i hi e he
    have hc : 64*(i/64)+i%64 < rows k b := by rw [Nat.div_add_mod]; exact hi
    have hf := W.sent_final s hx had hb hh ho (a := i%64) (u := e/64) (e := e%64)
      (by omega) hc (by omega) (by omega)
    rwa [Nat.div_add_mod,Nat.div_add_mod] at hf
  · intro e he j hj
    have hf := W.saved_final s hx had hb hh hs (a := j%2) (q := j/2) he (by omega) (by omega)
    rwa [Nat.div_add_mod] at hf

end Writes
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Writes.stored
#print axioms Lachesis.GatedDelta.Writes.confined
