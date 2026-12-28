import Kernels.MoeDispatch.Combine.Source
import Kernels.MoeDispatch.Combine.ShortSum

/-! # Zero, one or two inputs

The initialization writes zeros to all eight input words. A live source
replaces exactly four of them. -/

namespace Lachesis.Dispatch.Combine.Short
open Front Lachesis.Flow
open AllReduce (Track Record Location reply)

variable {C : Calls} {S : Launches} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good} {j r a i m y n : Nat} {d : Rows}

def zeros : Regs :=
  [(95,0),(96,0),(97,0),(98,0),(99,0),(100,0),(101,0),(102,0)]

set_option maxRecDepth 11000
set_option maxHeartbeats 1600000

private theorem clear_regs (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hn : n ≤ 2) (p : T.Walk i i 117 m (head n y a) []) :
    T.Walk i (i+10) (if n = 0 then 136 else 127) m (zeros ++ head n y a) [] := by
  have p := p.alu (ns:=[n,1]) (w:=ind (n=0)) h rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by decide)]
        unfold ind; split_ifs <;> omega)
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w:=ind (n=0)) h rfl rfl rfl
  rw [show (if ind (n=0) = 0 then 126+1 else 136) = (if n = 0 then 136 else 127) by
    by_cases he : n=0 <;> simp [he,ind]] at p
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem load (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hd : d.Valid (C.slots j)) (hs : Sources good t.1.val t.2.1.val C j r d)
    (hn : d.count ≤ 2) (ha : a < 896) (p : T.Walk i i 117 m (head d.count y a) []) :
    ∃ f, T.Walk i (i+delay d.count) 136 m (loaded (matrix d.count f) ++ head d.count y a)
      (pulls t.1.val t.2.1.val C j r d a i f) := by
  have p := clear_regs h hn p
  obtain ⟨n,peer,slot⟩ := d
  let d : Rows := ⟨n,peer,slot⟩
  change n ≤ 2 at hn
  by_cases empty : n = 0
  · subst n
    exact ⟨fun _ => .zero,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  have h0 : 0 < d.count := Nat.pos_of_ne_zero empty
  rw [ite_eq_right empty] at p
  have p := p.alu (ns:=[n,2]) (w:=ind (n≠2)) h rfl rfl rfl rfl rfl
    (by rw [setp_s32 (by omega) (by decide)]; simp [Cmp.test,ind]; split_ifs <;> omega)
  have p := fetch_ptr H h hc hr hj hd hs h0 p rfl rfl rfl
  have p := p.alu (ns:=[16*a]) (w:=16*a) h rfl rfl rfl rfl rfl (cvt_s (by omega))
  let a₀ := pointer C j r d 0
  have b₀ := (read_address H t hr hj hd h0 ha).1
  have p := p.alu (ns:=[a₀,16*a]) (w:=a₀+16*a) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt b₀)
  obtain ⟨f,p⟩ := fetch_vec H h hr hj hd h0 ha p rfl rfl
    (show some (ofInt 64 (↑(a₀+16*a)+0)) = some (a₀+16*a) from
      congrArg some (ofInt_add (by omega) b₀))
  have p := p.branch (w:=ind (n≠2)) h rfl rfl rfl
  by_cases two : n = 2
  · subst n
    have h1 : 1 < d.count := by change 1 < 2; decide
    have p := fetch_ptr H h hc hr hj hd hs h1 p rfl rfl rfl
    let a₁ := pointer C j r d 1
    have b₁ := (read_address H t hr hj hd h1 ha).1
    have p := p.alu (ns:=[a₁,16*a]) (w:=a₁+16*a) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt b₁)
    obtain ⟨g,p⟩ := fetch_vec H h hr hj hd h1 ha p rfl rfl
      (show some (ofInt 64 (↑(a₁+16*a)+0)) = some (a₁+16*a) from
        congrArg some (ofInt_add (by omega) b₁))
    exact ⟨fun k => if k=0 then f else g,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  · obtain rfl : n = 1 := by omega
    exact ⟨fun _ => f,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

end Lachesis.Dispatch.Combine.Short
