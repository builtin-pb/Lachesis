import Kernels.AllReduce.Bar.Word
import Kernels.AllReduce.OrderHangAligned

/-! # A pending wait uses only the completed part

The completed arrivals include all 896 lanes. Thus the coherence-last value, which a wait claiming to be blocked must test, has already advanced past phase zero. -/

namespace Lachesis.AllReduce.Stall
open Front Exec

variable {S : Launches} {C : Calls} (σ : Stall S C)

theorem init_at (l : Location) : ∃ e, σ.G.IsInit e ∧ σ.G.In e l := by
  obtain ⟨name,_,all,eq,_⟩ := σ.hx
  obtain ⟨x,hx⟩ := all (.init l) rfl
  have ev : σ.X.ev x = .init l (S.prog.init l) := by
    have he := eq x
    rw [hx] at he
    cases h : σ.X.ev x <;> rw [h] at he <;> cases he
    rfl
  have init : σ.X.IsInit x := ⟨_,_,ev⟩
  let w := (⟨x,σ.hang.1 x init⟩ : {x // σ.D x})
  exact ⟨w,(σ.hp.IsInit w).mpr init,(σ.hp.In w _).mpr (by simp [In,fp,w,ev])⟩

theorem bar_answer {l : Location}
    [lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone l]
    {q : Nat} {c : Nat × Nat} {e : σ.E} {t : S.Thread}
    (B : σ.G.BarWord l c q 896 (fun _ => 1) (fun _ => 0))
    (ht : σ.G.cta t = c)
    (all : ∀ u, σ.G.cta u = c → ∃ a, σ.G.Arrives l q 896 1 u a)
    (hw : σ.X.WaitsOn l 0 t e) : ¬σ.X.Blocked σ.D σ.G e := by
  classical
  rintro ⟨_,v,ret,no⟩
  obtain ⟨z,hi,hz⟩ := σ.init_at l
  obtain ⟨A,hA⟩ := B.finset
  obtain ⟨w,ww,wl,last⟩ := last_write (A:=A) σ.ok
    (fun x hx hn => (B.writes hx hn).imp_right fun ⟨u,h⟩ => (hA x).mpr ⟨u,h⟩)
    (fun x hx => by
      obtain ⟨_,arr⟩ := (hA x).mp hx
      exact ⟨(BarWord.arr_ev arr).2.1,(BarWord.arr_ev arr).2.2.1⟩) hi hz
  obtain ⟨s,hs,_⟩ := B.wv_bar σ.ok ww wl
  have obj : v.obj := ret.obj_of (w:=w) ⟨(BarWord.wait_ev hw).2.1,ww,wl,last⟩ (by rw [hs]; rfl)
  obtain ⟨a,l',⟨hl,wa,la,last'⟩,val⟩ := ret.object_source obj
  obtain ⟨_,_,_,ev⟩ := hw
  obtain rfl : l' = l := by simpa [In,fp_own ev,Ev.fp,lone.byte] using hl
  have passed : 0 < (σ.G.wv a).phase := B.last σ.ok (fun u hu => by
    obtain ⟨x,hx⟩ := all u hu
    exact ⟨x,hx,rfl⟩) ht wa la last'
  obtain ⟨s',hs',_⟩ := B.wv_bar σ.ok wa la
  rw [← val] at no
  simp [acc?,ev,Op.withVal,Op.answers,Cond.eval,hs',Val.phase] at no passed
  omega

end Lachesis.AllReduce.Stall
