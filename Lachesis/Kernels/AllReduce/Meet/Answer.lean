import Kernels.AllReduce.Meet.Lanes
import Kernels.AllReduce.Bar.Answer

/-! # No warp wait blocks with all lanes present

Count the arrivals in the completed part alone. The stalled execution need not itself be admitted. -/

namespace Lachesis.AllReduce.Stall
open Front Exec

variable {S : Launches} {C : Calls} (σ : Stall S C)
  {l : Location} [lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone l]
  {t : S.Thread} {i : Nat} {v : Val} {e : σ.E}

theorem meet_answer (count : σ.G.Counted l)
    (all : ∀ z : Fin 32, ∃ a, σ.G.Arrival l a ∧ σ.H.laneOf a = z)
    (ev : σ.X.ev e = .own t (t,i) 1 (.acc ⟨[l],.read .weak (.wait (.reached 32)) v⟩)) :
    ¬σ.X.Blocked σ.D σ.G e := by
  classical
  rintro ⟨_,u,ret,no⟩
  have finite : {a | σ.G.Arrival l a}.Finite := Counted.finite σ.H.graph l
  let A := finite.toFinset
  have hA (a) : a ∈ A ↔ σ.G.Arrival l a := by simp [A]
  have card : 32 ≤ A.card := by
    have full : Finset.univ ⊆ A.image σ.H.laneOf := by
      intro z _
      obtain ⟨a,h,hz⟩ := all z
      exact Finset.mem_image.mpr ⟨a,(hA a).mpr h,hz⟩
    have le := (Finset.card_le_card full).trans Finset.card_image_le
    rw [Finset.card_univ,Fintype.card_fin] at le
    exact le
  have writers (w) (hw : σ.G.Writes w) (hl : σ.G.In w l) : σ.G.IsInit w ∨ w ∈ A :=
    (count.writes hw hl).imp_right (hA w).mpr
  have here (a) (ha : a ∈ A) : σ.G.Writes a ∧ σ.G.In a l ∧ ¬σ.G.IsInit a := by
    obtain ⟨_,_,_,_,_,he⟩ := (hA _).mp ha
    exact ⟨by simp [Writes,acc?,he,Op.writes],by simp [In,fp_own he,Ev.fp,lone.byte],not_init_own he⟩
  have value (w) (hw : σ.G.Writes w) (hl : σ.G.In w l)
      (last : ∀ a, σ.G.Writes a → σ.G.In a l → ¬σ.G.co w a) :
      σ.G.wv w = .arrived A.card := by
    rcases writers w hw hl with init|mem
    · obtain ⟨a,h⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨wa,la,na⟩ := here a h
      exact (last a wa la (σ.ok.wf.co_init _ _ init wa ⟨_,hl,la⟩ (by rintro rfl; contradiction))).elim
    have eq : A.filter (σ.G.co · w) = A.erase w := by
      ext a
      rw [Finset.mem_filter,Finset.mem_erase]
      constructor
      · exact fun h => ⟨by rintro rfl; exact σ.ok.wf.co_irrefl _ h.2,h.1⟩
      · rintro ⟨ne,h⟩
        obtain ⟨wa,la,_⟩ := here a h
        exact ⟨h,(σ.ok.wf.co_total _ _ wa hw ⟨_,la,hl⟩ ne).resolve_right (last _ wa la)⟩
    rw [bar_count σ.ok (fun _ _ h g => count.one h g) writers
      (fun _ h => (hA _).mp h) count.init w mem,eq,Finset.card_erase_add_one mem]
  obtain ⟨z,hi,hz⟩ := σ.init_at l
  obtain ⟨w,hw,hl,last⟩ := last_write σ.ok writers (fun a h => ⟨(here a h).1,(here a h).2.1⟩) hi hz
  have obj : u.obj := ret.obj_of (w:=w) (l:=l)
    ⟨by simp [In,fp_own ev,Ev.fp,lone.byte],hw,hl,last⟩ (by rw [value w hw hl last]; rfl)
  obtain ⟨a,l',⟨ha,wa,la,end_⟩,val⟩ := ret.object_source obj
  obtain rfl : l' = l := by simpa [In,fp_own ev,Ev.fp,lone.byte] using ha
  rw [← val,value a wa la end_] at no
  simp [acc?,ev,Op.withVal,Op.answers,Cond.eval,card] at no

end Lachesis.AllReduce.Stall
