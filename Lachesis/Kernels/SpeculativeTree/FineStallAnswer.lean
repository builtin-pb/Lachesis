import Kernels.SpeculativeTree.FineStallBarAnswer
import Kernels.SpeculativeTree.ChunkCount
import Proofs.Kit.Warp.Participants

/-! # The active lanes answer a pending warp wait

Count actual arrivals in the admitted prefix. They include an injection
of the launched lanes in the warp, including a partial last warp. -/

namespace Lachesis.SpeculativeTree
open Front Exec
open Dispatch (barrier ballot rendezvous)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread} {i m : Nat}

theorem History.lane_launched (t : S.Thread) (q : Fin 32) :
    (S.prog.env t).lanes.testBit q ↔ t.2.2.val/32*32 + q.val < S.launches[t.1].ℓ.nthreads := by
  obtain ⟨κ,c,u⟩ := t
  have h := Warp.lane_launched (d:=S.launches[κ].d) (ℓ:=S.launches[κ].ℓ) (t:=(c,u)) q
  simp only [Launches.prog]
  split <;> exact h

namespace Stall
variable (σ : Stall S n calls) {b : σ.E}

open Classical in
private theorem counted_last {l : Location}
    [lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone l]
    (h : σ.H.X.Counted l) {A : Finset σ.H.E} (all : ∀ a, a ∈ A ↔ σ.H.X.Arrival l a) :
    ∃ w, σ.H.X.Writes w ∧ σ.H.X.In w l ∧
      (∀ f, σ.H.X.Writes f → σ.H.X.In f l → ¬σ.H.X.co w f) ∧ σ.H.X.wv w = .arrived A.card := by
  have hw (w) (wr : σ.H.X.Writes w) (hit : σ.H.X.In w l) : σ.H.X.IsInit w ∨ w ∈ A :=
    (h.writes wr hit).imp_right (all w).mpr
  have hev (x) (hx : x ∈ A) : σ.H.X.Writes x ∧ σ.H.X.In x l ∧ ¬σ.H.X.IsInit x := by
    obtain ⟨_,_,_,_,_,he⟩ := (all _).mp hx
    exact ⟨by simp [Writes,acc?,he,Op.writes],by simp [In,fp_own he,Ev.fp,lone.byte],not_init_own he⟩
  obtain ⟨w,ww,wl,last⟩ := σ.last_done hw (fun x hx => ⟨(hev x hx).1,(hev x hx).2.1⟩)
  refine ⟨w,ww,wl,last,?_⟩
  rcases hw w ww wl with hi|ha
  · have empty : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨wx,lx,ni⟩ := hev x hx
      exact last x wx lx (σ.ok.wf.co_init w x hi wx ⟨l,wl,lx⟩ (fun eq => ni (eq ▸ hi)))
    rw [empty,h.init w hi wl]; rfl
  have count := bar_count σ.H.ok (fun _ _ hl hl' => h.one hl hl') hw
    (fun x hx => (all x).mp hx) h.init
  have filt : A.filter (σ.H.X.co · w) = A.erase w := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨hx,co⟩
      exact ⟨fun eq => σ.ok.wf.co_irrefl _ (eq ▸ co),hx⟩
    rintro ⟨ne,hx⟩
    obtain ⟨wx,lx,-⟩ := hev x hx
    exact ⟨hx,(σ.ok.wf.co_total x w wx ww ⟨l,lx,wl⟩ ne).resolve_right (last x wx lx)⟩
  rw [count w ha,filt,Finset.card_erase_of_mem ha]
  have := Finset.card_pos.mpr ⟨w,ha⟩
  congr 1
  omega

theorem meet_answer {sem v}
    (blocked : σ.X.Blocked σ.D σ.G b)
    (ev : σ.X.ev b = .own t (t,i) 1 (.acc ⟨[(S.prog.env t).meet full m],
      .read sem (.wait (.reached ((S.prog.env t).peers full))) v⟩))
    (all : ∀ u : S.Thread, u.1=t.1 → u.2.1.val=t.2.1.val → u.2.2.val/32=t.2.2.val/32 →
      ∃ a q k s v, σ.H.X.ev a = .own u q k
        (.acc ⟨[(S.prog.env u).meet full m],.rmw s .rendezvousArrive none v⟩)) : False := by
  classical
  rw [History.meet] at ev
  let l := (some t.1.val, Loc.meet t.2.1.val (t.2.2.val / 32) full m)
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone l := inferInstance
  let A := (Counted.finite σ.H.graph l).toFinset
  have hA (a) : a ∈ A ↔ σ.H.X.Arrival l a := by simp [A]
  let L := {q : Fin 32 // (S.prog.env t).lanes.testBit q ∧ full.testBit q}
  have card : (S.prog.env t).peers full = Fintype.card L := by
    rw [Env.peers,Env.mates,← List.toFinset_card_of_nodup ((List.nodup_finRange 32).filter _),Fintype.card_subtype]
    exact congrArg _ (by ext; simp)
  let lane (q : L) : S.Thread :=
    ⟨t.1,t.2.1,⟨t.2.2.val/32*32+q.1.val,(History.lane_launched t q.1).mp q.2.1⟩⟩
  have arrived (q : L) : ∃ a r k s v, σ.H.X.ev a = .own (lane q) r k
      (.acc ⟨[l],.rmw s .rendezvousArrive none v⟩) := by
    have hw : (lane q).2.2.val/32 = t.2.2.val/32 := by dsimp [lane]; have := q.1.isLt; omega
    have h := all (lane q) rfl rfl hw
    rw [History.meet,hw] at h
    exact h
  choose a r k s v' has using arrived
  have sub : Finset.univ.image a ⊆ A := by
    intro e he
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp he
    exact (hA _).mpr ⟨_,_,_,_,_,has q⟩
  have inj : Function.Injective a := by
    intro q q' eq
    have he := has q
    rw [eq,has q'] at he
    have hl := congrArg (fun t : S.Thread => t.2.2.val) (Event.own.inj he).1
    dsimp [lane] at hl
    exact Subtype.ext (Fin.ext (by omega))
  have le : (S.prog.env t).peers full ≤ A.card := by
    rw [card,← Finset.card_univ,← Finset.card_image_of_injective _ inj]
    exact Finset.card_le_card sub
  obtain ⟨w,ww,wl,last,val⟩ := σ.counted_last (σ.H.counted t.1 _ _ full m) hA
  apply σ.answer blocked ww wl last rfl val
  · intro l'; simp [In,fp_own ev,Ev.fp,lone.byte,l]
  simp [acc?,ev,Op.withVal,Op.answers,Cond.eval,le]

end Stall
end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.Stall.meet_answer
