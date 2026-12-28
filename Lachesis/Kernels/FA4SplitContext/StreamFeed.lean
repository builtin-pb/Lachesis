import Kernels.FA4SplitContext.StreamGlobal
import Kernels.FA4SplitContext.CopyPrivate

/-! # Sources of ordinary global reads during split attention

Host arrays contribute only the active tensor bytes and the cumulative
lengths. For the other buffers an intervening write excludes the initial
contents. The count and counter come from the first launch. The loader
itself produces the descriptor, including bytes accessed by an exchange. -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec Tile
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {r w : H.E} {b : Loc}

set_option maxHeartbeats 1000000 in
theorem global_feed (V : Verification H)
    (ht : t.1.val=1) (who : H.X.thOf r=some t) (rd : H.X.Reads r) (plain : H.X.obj r=false)
    (hit : H.X.In r (none,b)) (_wr : H.X.Writes w) (ini : H.X.IsInit w)
    (hw : H.X.In w (none,b)) :
    (∃ n,H.X.wv w=.num n) ∨ H.X.Cause r w ∨
      ∃ z,H.X.Writes z ∧ H.X.In z (none,b) ∧ H.X.co w z ∧ z≠r ∧ H.X.Cause z r := by
  let ready := (∃ n,S.prog.init (none,b)=.num n) ∨
    ∃ z,H.X.Writes z ∧ ¬H.X.IsInit z ∧ H.X.In z (none,b) ∧ z≠r ∧ H.X.Cause z r
  suffices ready by
    rcases this with initial|⟨z,wz,nz,hz,ne,cause⟩
    · obtain ⟨l,v,ev⟩ := ini
      rw [In,fp,ev,List.mem_singleton] at hw
      subst l
      rw [wv,ev,H.graph.initial_value ev]
      exact .inl initial
    exact .inr (.inr ⟨z,wz,hz,H.ok.wf.co_init _ _ ini wz ⟨_,hw,hz⟩
      (fun eq => nz (eq ▸ ini)),ne,cause⟩)
  have first {z : H.E} {u : S.Thread} (hu : u.1.val=0) (source : H.X.thOf z=some u)
      (wz : H.X.Writes z) (nz : ¬H.X.IsInit z) (hz : H.X.In z (none,b)) : ready := by
    have lt : u.1.val<t.1.val := by omega
    refine .inr ⟨z,wz,nz,hz,?_,V.across lt source who (.inl rd) hz hit⟩
    rintro rfl
    cases Option.some.inj (source.symm.trans who)
    exact lt_irrefl _ lt
  have header {i k d : Nat} {x : Buffer} {v : Val}
      (kind : x ∈ [Buffer.cuQ,.cuK,.counts]) (fit : 4*d+4 ≤ c.bytes x)
      (ev : H.X.ev r=.own t (t,i) k (.acc ⟨words c p.ℓ x d,.read .weak .ret v⟩)) :
      ready := by
    by_cases count : x=.counts
    · subst x
      obtain ⟨j,hj,loc⟩ := W15.word_byte fit ev hit
      rw [Nat.add_assoc] at loc
      obtain ⟨z,rf,nz,cta⟩ := V.counts ht who rd hit _ (by omega) loc
      obtain ⟨wz,_,hz,_⟩ := H.ok.wf.rf_wf _ _ _ rf
      obtain ⟨u,source,cu⟩ := H.by_thread nz
      rw [cta] at cu
      exact first cu.symm source wz nz hz
    have given : x ∈ [Buffer.cuQ,.cuK,.q,.k] := by simp at kind ⊢; tauto
    rw [In,W15.word_fp fit ev] at hit
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp hit
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    left
    rw [←eq]
    exact ⟨_,H.input_byte given fit (List.mem_range.mp hj)⟩
  have sp : H.X.space (none,b)=.global := by rw [H.graph.space];rfl
  by_cases warp : t.2.2.val/32=15
  · obtain ⟨_,_,_,ev,_,effect⟩ := W15.observe V.F V.D V.G ht warp (V.all t) who
    rcases effect.heap ht ev hit sp with ⟨x,d,v,which,fit,h⟩|⟨_,inc⟩
    · exact header (by simp;tauto) fit h
    obtain ⟨z,u,hu,source,wz,nz,fz,_⟩ := Prepare.reset V.F (W15.ended ht inc (by simp [W15.update]))
    refine first hu source wz nz ?_
    unfold W15.update at inc
    rw [In,W15.word_fp (x:=.counter) (b:=0) le_rfl inc] at hit
    rwa [In,fz]
  have descriptor (fp : H.X.fp r = (workspace c p.ℓ t.2.1.val 0 128).map
      (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte) : ready := by
    have raw := hit
    rw [In,fp] at raw
    obtain ⟨j,hj,loc⟩ := MapProtect.atByte H ht (off:=0) (len:=128) le_rfl raw
    rw [Nat.add_assoc] at loc
    have := (map_slot H ht).1
    have room : 128*t.2.1.val+j<c.bytes .maps := by change _ < 128*c.slots;omega
    exact .inr (Input.maps_feed V.F V.D V.G V.R V.U V.C V.K V.all ht who rd hit room loc)
  cases ev : H.X.ev r with
  | init => exact (rd.not_init ⟨_,_,ev⟩).elim
  | unit z a =>
    cases (Input.unit_source V.F V.D V.G V.R V.U ht ev who hit sp).1 with
    | descriptor => exact descriptor (fp_unit ev)
    | @data x n col row h off v box =>
      rw [In,box.fetched ev] at hit
      obtain ⟨⟨u,e,y⟩,ha,eq⟩ := List.mem_map.mp hit
      obtain ⟨hi,hr⟩ := List.mem_filter.mp ha
      obtain ⟨_,he,hy⟩ := Strip.mem.mp hi
      left
      rw [←eq]
      exact ⟨_,box.initial H (r:=u) (e:=e) (y:=y) (of_decide_eq_true hr) he hy⟩
  | own u q k a =>
    obtain rfl : u=t := by simpa [thOf,ev] using who
    obtain ⟨i,_,rfl,_⟩ := H.own ev
    cases a <;> try simp [Exec.Reads,acc?,ev] at rd
    case acc y =>
      have less : u.2.2.val/32<15 := by have := (Tile.limits H ht).2;omega
      cases Input.thread V.F V.D V.G V.R V.C V.K ht less ev
          (by simpa [Exec.Reads,acc?,ev] using rd) with
      | header kind fit => exact header kind fit ev
      | mapEdit => exact descriptor (fp_own ev)
      | control obj => simp [Exec.obj,acc?,ev,obj] at plain
      | argument | sharedWord =>
        rw [In,fp_own ev] at hit
        obtain ⟨_,mem,eq⟩ := List.mem_map.mp hit
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        cases eq

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.global_feed
