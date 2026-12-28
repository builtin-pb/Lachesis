import Kernels.FA4SplitContext.W15Heap
import Kernels.FA4SplitContext.W15Readers
import Kernels.FA4SplitContext.CombineKnown

/-! # Actual byte sources at non-object reads in the scheduler warp -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Prepare
open Dispatch (Location)

variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w r : H.E} {l : Location} {x : Buffer}
  {i j b k n : Nat} {v : Val} {y : Ev Location}
  (F : Frame H) (D : Domains H) (G : Setup H) (ht : t.1.val = 1)
include F D ht

theorem known_input (fit : 4*b+4 ≤ c.bytes x) (kind : x = .cuQ ∨ x = .counts)
    (ev : H.X.ev r = .own t (t,i) k
      (.acc ⟨Tile.words c p.ℓ x b,.read .weak .ret v⟩))
    (rf : H.X.rf w l r) : H.X.wv w ≠ .leftover := by
  obtain ⟨wr,_,hw,hr⟩ := H.ok.wf.rf_wf _ _ _ rf
  rcases kind with rfl|rfl
  · have hb : b ≤ c.batch := by change 4*b+4 ≤ 4*(c.batch+1) at fit; omega
    rw [In,word_fp fit ev] at hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    obtain ⟨u,v',hwv⟩ := not_written F (.inl rfl) hb (D.query b hb) w z wr hw hz
    rw [In,fp,hwv,List.mem_singleton] at hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz

    subst u
    rw [wv,hwv,H.graph.initial_value hwv,H.input_byte (by simp) fit (List.mem_range.mp hq)]
    simp
  have hb : b < c.batch := by change 4*b+4 ≤ 4*c.batch at fit; omega
  obtain ⟨z,rf',ni,_⟩ := (count_value F D ht hb ev).2 l hr
  obtain rfl := H.ok.wf.rf_unique _ _ _ _ rf rf'
  obtain ⟨u,hu,at_⟩ := word_byte fit ev hr
  obtain ⟨one,_⟩ := publication_of F (ended ht ev (by simp)) hb .counts (.inr rfl) (D.counts b hb)
  exact one.known hu at_ wr ni hw

include G

theorem known_update (ev : H.X.ev r = .own t (t,i) k (update c p v))
    (rf : H.X.rf w l r) : H.X.wv w ≠ .leftover := by
  obtain ⟨z,u,hu,who,wz,nz,fz,vz,only⟩ := reset F (ended ht ev (by simp [update]))
  obtain ⟨wr,rd,hw,hr⟩ := H.ok.wf.rf_wf _ _ _ rf
  unfold update at ev
  rw [In,word_fp (x:=.counter) (b:=0) le_rfl ev] at hr
  have who' : H.X.thOf r = some t := by simp [thOf,ev]
  have cause := H.stream_access (show u.1.val < t.1.val by omega) who who' (.inl rd)
    (by simp [Plain,tcgen05,issueOf,ev]) (by simp [proxy,ev])

  have ne : z ≠ r := by
    rintro rfl
    cases Option.some.inj (who.symm.trans who')
    omega
  have ni : ¬H.X.IsInit w := fun init =>
    H.ok.no_read_init rf init wz (by rwa [In,fz]) nz ne cause
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
  by_cases first : (H.X.ctaOf w).1 = 0
  · rw [only w g wr ni hw hg first,vz]
    simp
  have mem := mem_updates.mpr (D.counter w g wr ni hw hg first)
  have val := ((ranks F D G).2.2 w mem).1
  obtain ⟨_,_,v',_,_,ev'⟩ := mem_updates.mp mem
  unfold update at ev'
  have actual := (show H.X.rv w = v' by rw [rv,acc?,ev']; rfl).symm.trans val
  rw [actual] at ev'
  rw [wv,acc?,ev']
  intro eq
  cases eq

theorem known_mail
    (ev : H.X.ev r = .own t (t,i) k
      (.acc ⟨Tile.shared t.2.1.val (2384+4*b) 4,.read .weak .ret v⟩))
    (hb : b < 4) (read : Reading H t.2.1.val r)
    (rf : H.X.rf w l r) : H.X.wv w ≠ .leftover := by
  obtain ⟨wr,_,hw,hr⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,shared_fp ev] at hr
  have hx := (Tile.limits H ht).1

  have ni : ¬ H.X.IsInit w := by
    have rs := read
    obtain ⟨u,j,m,s,v,n,q,y,hu,ux,_,lt,he,hq⟩ := read
    obtain ⟨d,⟨a,h,v',ha,ax,win,hd⟩,_⟩ := full_wait G hu ux hq
    have pick : Chosen S f t.2.1.val a := ⟨ha,ax,win rfl⟩
    rw [← ax] at hd hr ev hx rs
    have active := sender_live F D ha pick.2.2.1 (empty:=false) (v:=v') hd
    obtain ⟨b',⟨hb',lo,hi⟩,_⟩ := Call.request_of_ticket active
    obtain ⟨_,_,_,P,h⟩ := working F D G ha pick.2.2.1 hb' lo hi
    have ok : Exact P := h
    have mark := (release_mark P (empty:=false) (v:=v') hd (ok.bound hd)).1
    have chosen : Chosen S f a.2.1.val a := ax.symm ▸ pick
    obtain ⟨z,_,_,_,hz⟩ := publication P chosen mark (by change 732 < 734; decide) hd hb
    have wz : H.X.Writes z := by rw [Writes,acc?,hz]; rfl
    have nz := not_init_own hz
    have inz : H.X.In z l := by rwa [In,shared_fp hz]
    have ne : z ≠ r := by rintro rfl; rw [hz] at ev; cases ev
    exact fun init => H.ok.no_read_init rf init wz inz nz ne
      (to_reader F D G hx (inside hb hr) wz nz inz rs)
  rw [(packet_word F D G hx hb hr wr ni hw).2]
  simp

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.known_input
#print axioms Lachesis.FA4SplitContext.W15.known_update
#print axioms Lachesis.FA4SplitContext.W15.known_mail
