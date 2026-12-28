import Kernels.MoeDispatch.Combine.Optional
import Kernels.MoeDispatch.Combine.LongSum

/-! # Fetching the eight possible inputs

Only the first three branches are forced active. The remaining five
use the same guard, with the other successor keeping the zeros. -/

namespace Lachesis.Dispatch.Combine.Long
open Front Lachesis.Flow
open AllReduce (Track Record Location)

variable {C : Calls} {S : Launches} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good} {j r a i m y : Nat} {d : Rows}

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

private theorem input_records {κ x : Nat} (size : d.count ≤ 8) (f : Nat → Fetch) :
    pulls κ x C j r d a i f =
      (if 0 < d.count then pull κ x C j r d a i 0 (f 0) else []) ++
      (if 1 < d.count then pull κ x C j r d a i 1 (f 1) else []) ++
      (if 2 < d.count then pull κ x C j r d a i 2 (f 2) else []) ++
      (if 3 < d.count then pull κ x C j r d a i 3 (f 3) else []) ++
      (if 4 < d.count then pull κ x C j r d a i 4 (f 4) else []) ++
      (if 5 < d.count then pull κ x C j r d a i 5 (f 5) else []) ++
      (if 6 < d.count then pull κ x C j r d a i 6 (f 6) else []) ++
      (if 7 < d.count then pull κ x C j r d a i 7 (f 7) else []) := by
  obtain ⟨n,peers,slots⟩ := d
  change n ≤ 8 at size
  interval_cases n <;> rfl

private theorem skip {n k : Nat} (hn : n ≤ 8) (hk : k < 8) :
    AluOp.apply (.setp .ge 32 false) [k,n] = ind (n ≤ k) := by
  rw [a_geu,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem disjoin (p : Prop) [Decidable p] :
    AluOp.apply (.or 1) [0,ind p] = ind p := by
  by_cases h : p <;> simp only [ind,h,↓reduceIte] <;> rfl

theorem load (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hd : d.Valid (C.slots j)) (hs : Sources good t.1.val t.2.1.val C j r d)
    (hn : 2 < d.count) (ha : a < 896)
    (p : T.Walk i i 222 m (head d.count y a) []) :
    ∃ f, T.Walk i (i+delay d.count) 337 m
      (loaded (matrix d.count f) ++ (199,16*a)::head d.count y a)
      (pulls t.1.val t.2.1.val C j r d a i f) := by
  have within : AluOp.apply (.setp .ge 32 true) [16*a,14336] = 0 := by
    rw [a_ges,toInt_small (by decide),toInt_small (by omega)]
    exact ind_zero (by omega)
  have p := p.alu (ns:=[0,d.count]) (w:=ind (d.count ≤ 0)) h rfl rfl rfl rfl rfl
    (skip hd.size (by decide))
  have p := p.alu (ns:=[16*a]) (w:=16*a) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
  have p := p.alu (ns:=[16*a,14336]) (w:=0) h rfl rfl rfl rfl rfl within
  have p := p.alu (ns:=[0,ind (d.count ≤ 0)]) (w:=ind (d.count ≤ 0)) h rfl rfl rfl rfl rfl
    (disjoin _)
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  rw [show i + 8 = clock i d.count 0 230 by unfold clock; omega] at p
  obtain ⟨f0,p⟩ := optional (k:=0) (pc:=230) H h hc hr hj hd hs hn ha p rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) ⟨rfl,rfl,rfl,rfl,trivial⟩ rfl rfl
  have p := p.alu (ns:=[16*a,14336]) (w:=0) h rfl rfl rfl rfl rfl within
  have p := p.unpack (v:=word d.count 0 f0 3) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 0 f0 2) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 0 f0 1) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 0 f0 0) h rfl rfl rfl
  have p := p.alu (ns:=[1,d.count]) (w:=ind (d.count ≤ 1)) h rfl rfl rfl rfl rfl
    (skip hd.size (by decide))
  have p := p.alu (ns:=[0,ind (d.count ≤ 1)]) (w:=ind (d.count ≤ 1)) h rfl rfl rfl rfl rfl
    (disjoin _)
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  rw [show clock i d.count 1 234 + 11 = clock i d.count 1 245 by unfold clock; omega] at p
  obtain ⟨f1,p⟩ := optional (k:=1) (pc:=245) H h hc hr hj hd hs hn ha p rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) ⟨rfl,rfl,rfl,rfl,trivial⟩ rfl rfl
  have p := p.alu (ns:=[16*a,14336]) (w:=0) h rfl rfl rfl rfl rfl within
  have p := p.unpack (v:=word d.count 1 f1 3) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 1 f1 2) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 1 f1 1) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 1 f1 0) h rfl rfl rfl
  have p := p.alu (ns:=[2,d.count]) (w:=ind (d.count ≤ 2)) h rfl rfl rfl rfl rfl
    (skip hd.size (by decide))
  have p := p.alu (ns:=[0,ind (d.count ≤ 2)]) (w:=ind (d.count ≤ 2)) h rfl rfl rfl rfl rfl
    (disjoin _)
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  rw [show clock i d.count 2 249 + 11 = clock i d.count 2 260 by unfold clock; omega] at p
  obtain ⟨f2,p⟩ := optional (k:=2) (pc:=260) H h hc hr hj hd hs hn ha p rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) ⟨rfl,rfl,rfl,rfl,trivial⟩ rfl rfl
  have p := p.alu (ns:=[16*a,14336]) (w:=0) h rfl rfl rfl rfl rfl within
  have p := p.unpack (v:=word d.count 2 f2 3) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 2 f2 2) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 2 f2 1) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 2 f2 0) h rfl rfl rfl
  have p := p.alu (ns:=[3,d.count]) (w:=ind (d.count ≤ 3)) h rfl rfl rfl rfl rfl
    (skip hd.size (by decide))
  have p := p.alu (ns:=[0,ind (d.count ≤ 3)]) (w:=ind (d.count ≤ 3)) h rfl rfl rfl rfl rfl
    (disjoin _)
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  rw [show clock i d.count 3 264 + 11 = clock i d.count 3 275 by unfold clock; omega] at p
  obtain ⟨f3,p⟩ := optional (k:=3) (pc:=275) H h hc hr hj hd hs hn ha p rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) ⟨rfl,rfl,rfl,rfl,trivial⟩ rfl rfl
  have p := p.alu (ns:=[16*a,14336]) (w:=0) h rfl rfl rfl rfl rfl within
  have p := p.unpack (v:=word d.count 3 f3 3) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 3 f3 2) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 3 f3 1) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 3 f3 0) h rfl rfl rfl
  have p := p.alu (ns:=[4,d.count]) (w:=ind (d.count ≤ 4)) h rfl rfl rfl rfl rfl
    (skip hd.size (by decide))
  have p := p.alu (ns:=[0,ind (d.count ≤ 4)]) (w:=ind (d.count ≤ 4)) h rfl rfl rfl rfl rfl
    (disjoin _)
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  rw [show clock i d.count 4 279 + 11 = clock i d.count 4 290 by unfold clock; omega] at p
  obtain ⟨f4,p⟩ := optional (k:=4) (pc:=290) H h hc hr hj hd hs hn ha p rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) ⟨rfl,rfl,rfl,rfl,trivial⟩ rfl rfl
  have p := p.alu (ns:=[16*a,14336]) (w:=0) h rfl rfl rfl rfl rfl within
  have p := p.unpack (v:=word d.count 4 f4 3) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 4 f4 2) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 4 f4 1) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 4 f4 0) h rfl rfl rfl
  have p := p.alu (ns:=[5,d.count]) (w:=ind (d.count ≤ 5)) h rfl rfl rfl rfl rfl
    (skip hd.size (by decide))
  have p := p.alu (ns:=[0,ind (d.count ≤ 5)]) (w:=ind (d.count ≤ 5)) h rfl rfl rfl rfl rfl
    (disjoin _)
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  rw [show clock i d.count 5 294 + 11 = clock i d.count 5 305 by unfold clock; omega] at p
  obtain ⟨f5,p⟩ := optional (k:=5) (pc:=305) H h hc hr hj hd hs hn ha p rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) ⟨rfl,rfl,rfl,rfl,trivial⟩ rfl rfl
  have p := p.unpack (v:=word d.count 5 f5 3) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 5 f5 2) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 5 f5 1) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 5 f5 0) h rfl rfl rfl
  have p := p.alu (ns:=[6,d.count]) (w:=ind (d.count ≤ 6)) h rfl rfl rfl rfl rfl
    (skip hd.size (by decide))
  have p := p.alu (ns:=[0,ind (d.count ≤ 6)]) (w:=ind (d.count ≤ 6)) h rfl rfl rfl rfl rfl
    (disjoin _)
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  rw [show clock i d.count 6 309 + 10 = clock i d.count 6 319 by unfold clock; omega] at p
  obtain ⟨f6,p⟩ := optional (k:=6) (pc:=319) H h hc hr hj hd hs hn ha p rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) ⟨rfl,rfl,rfl,rfl,trivial⟩ rfl rfl
  have p := p.unpack (v:=word d.count 6 f6 3) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 6 f6 2) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 6 f6 1) h rfl rfl rfl
  have p := p.unpack (v:=word d.count 6 f6 0) h rfl rfl rfl
  have p := p.alu (ns:=[7,d.count]) (w:=ind (d.count ≤ 7)) h rfl rfl rfl rfl rfl
    (skip hd.size (by decide))
  have p := p.alu (ns:=[0,ind (d.count ≤ 7)]) (w:=ind (d.count ≤ 7)) h rfl rfl rfl rfl rfl
    (disjoin _)
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  rw [show clock i d.count 7 323 + 10 = clock i d.count 7 333 by unfold clock; omega] at p
  obtain ⟨f7,p⟩ := optional (k:=7) (pc:=333) H h hc hr hj hd hs hn ha p rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) ⟨rfl,rfl,rfl,rfl,trivial⟩ rfl rfl
  let f (k : Nat) := [f0,f1,f2,f3,f4,f5,f6,f7].getD k .zero
  refine ⟨f,?_⟩
  have size := hd.size
  rw [input_records size,show i+delay d.count = clock i d.count 8 337 by unfold delay clock; omega]
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Combine.Long
#print axioms Lachesis.Dispatch.Combine.Long.load
