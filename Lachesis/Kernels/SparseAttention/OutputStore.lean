import Kernels.SparseAttention.OutputPlan
import Kernels.SparseAttention.OutputPair

/-! # A single store of eight results. The written word itself witnesses
the normalization, including all choices on NaNs. -/

namespace Lachesis.SparseAttention.Walk
open Front Lachesis.Flow Output

theorem oWrite8 {k : KLaunch} {d : KDecoded} {t : Thread k} {b : Regs} {q : Tree}
    {n m pc a s j v x w : Nat} {src : Src Nat} {xs : Nat → Nat}
    (h : Setup k d) (hs : s < 3) (hl : t.2.val < 128) (hj : j < 4) (hv : v < 8)
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.st .weak (.sp .shared) 16 (.disp x 32 0) [src]))
    (ha : b.lookup x = some (adr (dest s t.2 j v)))
    (hz : opd 0 b src = some w) (hw : Words xs a w)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b
      (.ask (chunk t.1 (dest s t.2 j v) a xs) (fun _ _ => q)) := by
  obtain ⟨hb,al⟩ := dest_ok hs hl hj hv
  let o := dest s t.2 j v
  have loc : (env k d t).elems (.sp .shared) 16 1 (adr o) = some [smBytesAt t.1 o 16] := by
    rw [Env.elems_one,h.bytesOwn t (.inl rfl) hb (by decide) al (by decide)]
    rfl
  have da : opd 0 b (.disp x 32 0) = some (adr o) := by
    have bound : adr o < 2^32 := by unfold o adr; unfold smBytes at hb; omega
    rw [opd,ha]; change some (ofInt 32 (((adr o) : Int)+0)) = _
    rw [add_zero,ofInt_nat bound]
  have step (st : State) (a' : At (fun _ => True) st pc m b) (u z) :
      Instr.step (env k d t) st u z (.st .weak (.sp .shared) 16 (.disp x 32 0) [src]) =
        some (⟨[[.acc ⟨smBytesAt t.1 o 16,.write .weak w⟩]],[]⟩,st.adv) := by
    have val : vals 0 b [src] = some [w] := by rw [vals,hz,vals]
    simp only [Instr.step,a'.kn.opd (h.ofText t) da,a'.kn.opds (h.ofText t) val,
      List.length_singleton,loc,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    change some ((⟨[[.acc ⟨smBytesAt t.1 o 16,.write .weak (w%2^128)⟩]],[]⟩ : Rec),st.adv) = _
    rw [Nat.mod_eq_of_lt hw.1]
  refine issue (h.ofText t) hp hc (fun st a' => ⟨.all,.all,_,_,step st a' _ _⟩) ?_
  intro st r z u p hst he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step st hst u p).symm.trans he))
  exact ⟨⟨w,hw,rfl⟩,fun _ _ => ⟨hst.mt,cont _ hst.next⟩⟩

end Lachesis.SparseAttention.Walk
