import Kernels.MoeDispatch.Combine.Poll

/-! # The part of every combine thread through the empty-rank test -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {r n x u i : Nat}

set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

private theorem read_phase (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (ok : AllowsParams (S:=S) t.1 allow) (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r)
    (p : T.Walk (i+3) (i+3) 20 0 ((15,u)::afterGrid r n x u) []) :
    ∃ f c, T.Walk (i+3) (i+6) 23 0 (atSignal r n x u (reply f c 0))
      (phaseRead (S:=S) t.1 C r i f) := by
  subst r
  let r := t.1.val%8
  let b := C.buffer r r
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have reg := H.buffers_at t.1 hr
  have bound : b < 2^64 := lt_of_le_of_lt (Nat.le_add_right _ _) reg.bound
  have al := H.contract.valid.buffer_aligned hr r
  unfold r at al
  have lim : 0 + 4*1 ≤ At.size C.capacity := by
    unfold At.size At.contributions At.align At.combine
    omega
  have p := read_field H h ok hc p rfl rfl rfl rfl (by decide) (table H t.1 hc).phase
  have p := p.alu (ns:=[b]) (w:=b) h rfl rfl rfl rfl rfl rfl
  obtain ⟨f,c,p⟩ := p.read1 h rfl rfl
    (show some (ofInt 64 (↑b+0)) = some b from congrArg some (ofInt_add (by omega) bound))
    (H.elems_heap t (.inl rfl) reg (by decide) (by unfold r; omega) lim)
  exact ⟨f,c,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

private theorem notify (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (ok : AllowsParams (S:=S) t.1 allow) (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r)
    (hn : n ≤ 16384) (hx : x < 16384) (hu : u < 256)
    (p : T.Walk i i 17 0 (afterGrid r n x u) []) :
    ∃ f c s, T.Walk i (checkAt x u i) Site.combineCheck 0 (atCheck n x u)
      (announce (S:=S) t.1 C r x u i f c s) := by
  have eq : AluOp.apply (.setp .eq 32 true) [n,0] = ind (n = 0) := by
    rw [setp_s32 (by omega) (by decide)]
    simp [Cmp.test,ind]
  have p := p.alu (ns:=[u]) (w:=u) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[u,31]) (w:=ind (31 < u)) h rfl rfl rfl rfl rfl
    (by rw [a_gtu,Nat.mod_eq_of_lt (by decide : 31 < 2^32),Nat.mod_eq_of_lt (by omega)])
  have p := p.branch (w:=ind (31 < u)) h rfl rfl rfl
  by_cases hw : u < 32
  · rw [ite_eq_left (ind_zero (by omega : ¬31 < u))] at p
    obtain ⟨f,c,q⟩ := read_phase (i:=i) (n:=n) (x:=x) (u:=u) H h ok hc hr
      (p.resume.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial))
    have a := say (i:=i) H h ok hc hr hx hw q.resume
    obtain ⟨s,w⟩ := wait_peer H h ok hc hr hw a.resume
    have g := (((p.join q).join a).join w).one
      (out:=⟨[[.fence (.thread .acquire .sys)]],[]⟩) h rfl rfl (fun _ _ => rfl)
    have g := g.alu (ns:=[n,0]) (w:=ind (n=0)) h rfl rfl rfl rfl rfl eq
    refine ⟨f,c,s,?_⟩
    rw [checkAt,ite_eq_left hw,announce,ite_eq_left hw]
    exact g.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right (ind_ne.mpr (by omega : 31 < u))] at p
    have p := p.alu (ns:=[n,0]) (w:=ind (n=0)) h rfl rfl rfl rfl rfl eq
    refine ⟨.all,.all,.all,?_⟩
    rw [checkAt,ite_eq_right hw,announce,ite_eq_right hw]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem prelude {H : History S C} (P : H.Prefix t allow)
    (ok : AllowsParams (S:=S) t.1 allow) (hc : t.1.val/8%6 = 5) :
    Nonempty (Prelude P (t.1.val%8) (C.rows (t.1.val/48) (t.1.val%8)) t.2.1.val t.2.2.val) := by
  have hr : t.1.val%8 < 8 := Nat.mod_lt _ (by decide)
  have h := H.combine_text t hc
  have hold := H.contract.valid.step _ (H.contract.bound t.1)
  have hn := (hold.2.2.1 _ hr).trans (hold.2.1.trans H.contract.valid.room)
  obtain ⟨hx,hu⟩ := H.combine_dims t hc
  have enter := P.beginAt (H.combine_regs t hc)
  have g := reach_grid H h ok hc rfl rfl hx enter.resume
  obtain ⟨f,c,s,k⟩ := notify H h ok hc rfl hn (by omega) hu g.resume
  exact ⟨f,c,s,(enter.join g).join k⟩

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.prelude
