import Kernels.MoeDispatch.Combine.Signal

/-! # Reading one peer's announcement and acquiring it

All the lanes of the first warp issue the acquire. The first eight
take their one spin before it. -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {r n x u i z : Nat}

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

private theorem spin_peer (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (ok : AllowsParams (S:=S) t.1 allow) (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r)
    (hu : u < 8)
    (p : T.Walk (i+2) (i+2) 41 0 (atSignal r n x u z) []) :
    ∃ s, T.Walk (i+2) (i+12) 51 0 (atSignal r n x u z) (poll (S:=S) t.1 C r u i z s) := by
  subst r
  let r := t.1.val%8
  let b := C.buffer r r
  let o := At.combine C.capacity u
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨bound,mem,_⟩ := flag_mem H t hr hu
  have p := p.alu (ns:=[r,8]) (w:=r*8) h rfl rfl rfl rfl rfl (mulWide32 _ (by omega) (by decide))
  have p := p.alu (ns:=[262144,r*8]) (w:=262144+8*r) h rfl rfl rfl rfl rfl
    (by rw [a_add]; omega)
  have p := read_field H h ok hc p rfl rfl
    (show some (ofInt 64 (↑(262144+8*r)+2056)) = some (262144+(2056+8*r)) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (by omega) (by omega) ((table H t.1 hc).flag r hr)
  have p := p.alu (ns:=[u]) (w:=u) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[u,4]) (w:=u*4) h rfl rfl rfl rfl rfl (a_wide (by omega) (by decide))
  have p := p.alu (ns:=[b+At.combine C.capacity 0,u*4]) (w:=b+o) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.add_assoc,flag_offset]; exact Nat.mod_eq_of_lt bound)
  obtain ⟨s,v,w,p⟩ := p.poll (pc:=Site.combineSpin) (d:=38) (g:=19) (a:=37) (phase:=z) h rfl rfl
    (show some (ofInt 64 (↑(b+o)+0)) = some (b+o) from
      congrArg some (ofInt_add (by omega) bound)) mem (by decide) rfl
  have p := p.alu (ns:=[u,32]) (w:=u+32) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have p := p.alu (ns:=[u+32,8]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by decide)]; exact ind_zero (by omega))
  have p := p.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl] at p
  exact ⟨s,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

theorem wait_peer (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (ok : AllowsParams (S:=S) t.1 allow) (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r)
    (hu : u < 32)
    (p : T.Walk i i 39 0 (atSignal r n x u z) []) :
    ∃ s, T.Walk i (i+(if u < 8 then 12 else 2)) 51 0 (atSignal r n x u z)
      (if u < 8 then poll (S:=S) t.1 C r u i z s else []) := by
  have p := p.alu (ns:=[u,8]) (w:=ind (8 ≤ u)) h rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by decide),toInt_small (by omega)]; simp)
  have p := p.branch (w:=ind (8 ≤ u)) h rfl rfl rfl
  by_cases yes : u < 8
  · rw [ite_eq_left (ind_zero (by omega : ¬8 ≤ u))] at p
    obtain ⟨s,q⟩ := spin_peer (i:=i) (z:=z) (x:=x) (n:=n) H h ok hc hr yes
      (p.resume.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial))
    exact ⟨s,by simp only [yes,↓reduceIte]; exact p.join q⟩
  · rw [ite_eq_right (ind_ne.mpr (by omega : 8 ≤ u))] at p
    refine ⟨.all,?_⟩
    simp only [yes,↓reduceIte]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Combine
