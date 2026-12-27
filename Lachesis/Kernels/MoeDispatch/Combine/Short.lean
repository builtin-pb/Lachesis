import Kernels.MoeDispatch.Combine.ShortLoad

/-! # One short iteration and its back edge -/

namespace Lachesis.Dispatch.Combine.Short
open Front Lachesis.Flow
open AllReduce (Track Record Location)

variable {C : Calls} {S : Launches} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good} {j r a i m x : Nat} {d : Rows}

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem iteration (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hd : d.Valid (C.slots j)) (hs : Sources good t.1.val t.2.1.val C j r d)
    (hn : d.count ≤ 2) (ha : a < 896) (block : t.2.1.val = x) (hx : x < C.rows j r)
    (p : T.Walk i i 117 m (head d.count (output C j r x) a) []) :
    ∃ v : Vector, v.correct d.count ∧ T.Walk i (i+cost d.count)
      (if a+256 < 896 then 117 else 179) m (head d.count (output C j r x) (a+256))
      (body t.1.val x C j r d a i v) := by
  subst x
  let y := output C j r t.2.1.val
  obtain ⟨hy,mem⟩ := write_address H t hc hr hj hx ha
  obtain ⟨f,p⟩ := load H h hc hr hj hd hs hn ha p
  obtain ⟨v,hv,q⟩ := sum h hn (zero_pad _ _) ha hy p.resume
  have q := q.put (xs:=[v 0,v 1,v 2,v 3]) h rfl rfl
    (show some (ofInt 64 (↑(y+16*a)+0)) = some (y+16*a) from
      congrArg some (ofInt_add (by omega) hy)) rfl mem
  have q := q.alu (ns:=[16*a,4096]) (w:=16*(a+256)) h rfl rfl rfl rfl rfl (by rw [a_add]; omega)
  have q := q.alu (ns:=[16*(a+256),14336]) (w:=ind (a+256 < 896)) h rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by decide)]; unfold ind; split_ifs <;> omega)
  have q := q.branch (w:=ind (a+256 < 896)) h rfl rfl rfl
  rw [show (if ind (a+256 < 896) = 0 then 178+1 else 117) =
    (if a+256 < 896 then 117 else 179) by
      by_cases lt : a+256 < 896 <;> simp [lt,ind]] at q
  refine ⟨⟨f,v⟩,hv,?_⟩
  simp only [body,saveAt,cost,hn,↓reduceIte,← Nat.add_assoc]
  exact (p.join q).keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Combine.Short
#print axioms Lachesis.Dispatch.Combine.Short.iteration
