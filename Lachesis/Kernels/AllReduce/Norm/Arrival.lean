import Kernels.AllReduce.Norm.Barrier

/-! # Warp zero waits before the block contributes to the counter -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread}
  {T : Track (S.prog.env t) (Follows (S := S) t.1)}
  {j r n x u i : Nat} {v : VectorRead}

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem increment (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (p : T.Walk i i 51 1 (atLoad C r n x u v) []) :
    ∃ a, T.Walk i (i+3) 55 1 (atLoad C r n x u v) [(i+1,countAdd t.1.val a)] := by
  have p := p.alu (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl
  let b := C.place (8+r)
  have g := hl.words_at (H.admits t.1)
  have hb : b+36 < 2^64 := g.bound
  have ha : 16 ∣ b := (H.contract.aligned.2.2 _).1
  have mem := H.bytes_heap t (.inl rfl) g (by decide : 0<4)
    (show (b+32)%4 = 0 by omega) (by decide)
  have addr := p.here.kn.opd h (a := .disp 30 64 0) (v := b+32)
    (show some (ofInt 64 (↑(b+32)+0)) = some (b+32) from congrArg some (ofInt_add (by omega) (by omega)))
  have step (a : Told) (c : Pick) :
      Instr.step (S.prog.env t) (T.state (i+1)) a c (.redAsync (.strong (.relaxed,.release) .gpu)
        4 (.alu (.add 32)) (.disp 30 64 0) (.reg 56) none) =
      some (countAdd t.1.val (a.unit 0 0), (T.state (i+1)).adv) := by
    rw [Instr.step,addr]
    simp only [Option.bind_eq_bind,Option.bind_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    rw [mem]
    simp only [Option.bind_some,p.here.kn.opd h (a := .reg 56) (v := 1) rfl]
    rfl
  obtain ⟨a,c,hs⟩ := T.took (p.here.fetch h rfl rfl) ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step a c)))
  have q : T.Walk i (i+2) 53 1 ((56,1)::atLoad C r n x u v) [(i+1,countAdd t.1.val (a.unit 0 0))] :=
    ⟨p.path.act (p.live h rfl) hr,by rw [hz]; exact p.here.next⟩
  exact ⟨_,(q.jump h rfl rfl).keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

theorem arrive (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (hn : 8 ≤ t.1.val%16) (hu : u < 896) (lane : t.2.2.val = u)
    (p : T.Walk (i+48) (i+48) (if u<32 then 48 else 54) 0 (atLoad C r n x u v) []) :
    ∃ a b, T.Walk (i+48) (afterArrival u i) 55 1 (atLoad C r n x u v)
      (arrivals (S := S) t i a b) := by
  subst u
  have h := H.norm_text t hn
  obtain ⟨a,q⟩ := count_bar H hn p rfl
  unfold afterArrival arrivals
  by_cases warp : t.2.2.val < 32
  · rw [ite_eq_left warp] at q ⊢
    have q := q.alu (ns := [t.2.2.val,0]) (w := ind (t.2.2.val ≠ 0)) h rfl rfl rfl rfl rfl
      (by rw [a_ne,Nat.mod_eq_of_lt (by omega : t.2.2.val < 2^32)]; rfl)
    have q := q.branch (w := ind (t.2.2.val ≠ 0)) h rfl rfl rfl
    by_cases leader : t.2.2.val = 0
    · rw [ite_eq_left (ind_zero (not_not.mpr leader))] at q
      obtain ⟨b,r⟩ := increment H hl h (q.keep (atLoad C r n x t.2.2.val v)
        (by repeat' first | refine ⟨rfl,?_⟩ | trivial)).resume
      refine ⟨a,b,?_⟩
      simp only [ite_eq_left leader]
      exact q.join r
    · have nn : ind (t.2.2.val ≠ 0) ≠ 0 := ind_ne.mpr leader
      rw [ite_eq_right nn] at q
      refine ⟨a,.num 0,?_⟩
      simp only [ite_eq_right leader,List.append_nil]
      exact q.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right warp] at q ⊢
    refine ⟨a,.num 0,?_⟩
    simp only [ite_eq_right (show t.2.2.val ≠ 0 by omega),List.append_nil]
    exact q

end Lachesis.AllReduce.Norm
