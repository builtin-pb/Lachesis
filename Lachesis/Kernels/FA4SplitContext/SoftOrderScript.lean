import Kernels.FA4SplitContext.SoftOrderBlocks
import Kernels.FA4SplitContext.CorrChainScript

/-! # The selected wait and after-fence in each W12 turn

The first QK of either group can start without a previous commit.
The lower two PV strips follow the first wait. The upper two follow
both waits. QK overwriting either region follows all four strips. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Route
open Front Flow Prepare Tile Matrix Progress
open Tile.Loader (NoCopy Quiet)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched} {t : S.Thread}
  {e : Env Reg Location} {x u i j k n pc st b v r : Nat} {hi odd : Bool}
  {xs : List (Entry Location)}

attribute [local simp] NoCopy.load NoCopy.twin NoCopy.wait NoCopy.arrive NoCopy.endStep
  NoCopy.fence NoCopy.meeting Quiet.nil Quiet.cons Quiet.append

private theorem initial :
    Passage x u hi cleared (initialScores e e.lane x i k ++ nextScores e e.lane x i k) shut := by
  have first : ∃ a, Passage x u hi cleared (Matrix.give e e.lane 1698 x 96) a ∧ (1=u → a=cleared) := by
    by_cases h : 1=u
    · exact ⟨cleared,.pass (by omega),fun _ => rfl⟩
    exact ⟨shut,.finish,fun p => (h p).elim⟩
  obtain ⟨a,post,guard⟩ := first
  refine Passage.append (b:=a) ?_ ?_
  · exact (((((Passage.dots (fun _ => rfl)).append post).before NoCopy.meeting).before
      NoCopy.meeting).before NoCopy.wait).before NoCopy.wait
  exact ((((Passage.dots guard).append .finish).append .finish).before
    NoCopy.meeting).before NoCopy.wait

private theorem packet (e : Env Reg Location) (x pc j st k r v u : Nat) (hi odd : Bool)
    (h : Quiet xs) :
    ∃ a, Passage x u hi shut (observe r (shared x (112+8*v) 8) odd ::
      (xs ++ Matrix.sums e e.lane pc x v st k j)) a ∧ (v=u → a=cleared) := by
  by_cases eq : v=u
  · subst v
    refine ⟨cleared,?_,fun _ => rfl⟩
    have seen : Passage x u hi shut [observe r (shared x (112+8*u) 8) odd] (first hi) := by
      cases hi
      · exact .wait
      exact .quiet (by simp)
    exact seen.append ((Passage.quiet h).append .sums)
  exact ⟨shut,((Passage.quiet h).append (.other eq)).before NoCopy.wait,fun g => (eq g).elim⟩

private theorem low (e : Env Reg Location) (x k j : Nat) :
    Passage x u hi shut (Matrix.lower e e.lane x k j) shut := by
  let v := 2*k+1
  obtain ⟨a,L,A⟩ := packet e x 1818 j (v%4) (k%2) 1807 0 u hi (Phase.odd .parity (k%2))
    (xs:=[exchange e 1814 (fun _ => 32),exchange e 1815 (fun _ => loV (v%4)),
      exchange e 1817 (fun _ => 128)]) (by simp)
  have mid : Quiet [observe 1847 (shared x (fullOff (v+1)) 8) (Phase.odd .parity (consumer (v+1))),
      exchange e 1853 (fun _ => loK ((v+1)%4))] := by simp
  have q := Passage.dots (e:=e) (x:=x) (pc:=1855) (st:=(v+1)%4) (hi:=hi) A
  have end_ := Passage.finish (u:=u) (a:=a) (hi:=hi) (e:=e) (x:=x) (pc:=1932) (o:=96)
  exact (((L.append (.quiet mid)).append q).append end_).before NoCopy.wait

private theorem high (e : Env Reg Location) (x k j : Nat) :
    Passage x u hi shut (Matrix.upper e e.lane x k j) shut := by
  let v := 2*k+1
  obtain ⟨a,L,A⟩ := packet e x 1941 j (v%4) (k%2) 1936 1 u hi (Phase.odd .parity (k%2))
    (xs:=[exchange e 1938 (fun _ => 96),exchange e 1940 (fun _ => 256)]) (by simp)
  have mid := Passage.pass (u:=u) (a:=a) (hi:=hi) (e:=e) (x:=x) (pc:=1962)
    (o:=emptyOff v) (by unfold emptyOff; omega)
  have q := Passage.dots (e:=e) (x:=x) (pc:=1967) (st:=(v+1)%4) (hi:=hi) A
  have d := Passage.finish (u:=u) (a:=a) (hi:=hi) (e:=e) (x:=x) (pc:=2044) (o:=104)
  exact (((L.append mid).append q).append d).append
    (Passage.finish (e:=e) (x:=x) (pc:=2048) (o:=emptyOff (v+1)))

private theorem last : Passage x u hi shut (lastPair e e.lane x k j) shut := by
  let v := 2*k+1
  obtain ⟨a,L,_⟩ := packet e x 2086 j (v%4) (k%2) 2075 0 u hi (Phase.odd .parity (k%2))
    (xs:=[exchange e 2082 (fun _ => 32),exchange e 2083 (fun _ => loV (v%4)),
      exchange e 2085 (fun _ => 128)]) (by simp)
  obtain ⟨b,H,_⟩ := packet e x 2116 j (v%4) (k%2) 2111 1 u hi (Phase.odd .parity (k%2))
    (xs:=[exchange e 2113 (fun _ => 96),exchange e 2115 (fun _ => 256)]) (by simp)
  have i := Passage.finish (a:=shut) (u:=u) (hi:=hi) (e:=e) (x:=x) (pc:=2063) (o:=16)
  have w := Passage.finish (a:=shut) (u:=u) (hi:=hi) (e:=e) (x:=x) (pc:=2067) (o:=24)
  have d := Passage.finish (a:=a) (u:=u) (hi:=hi) (e:=e) (x:=x) (pc:=2107) (o:=160)
  have s := Passage.finish (a:=b) (u:=u) (hi:=hi) (e:=e) (x:=x) (pc:=2137) (o:=168)
  have end_ := Passage.finish (a:=shut) (u:=u) (hi:=hi) (e:=e) (x:=x) (pc:=2141) (o:=emptyOff v)
  have start : Quiet [observe 2074 (shared x (fullOff v) 8) (Phase.odd .parity (consumer v))] :=
    by simp
  have chain := ((((((i.append w).append (.quiet start)).append L).append d).append H).append s).append end_
  apply Passage.before _ NoCopy.fence
  simpa only [lastPair,v,List.append_assoc,List.cons_append,List.nil_append] using chain

private theorem middle : Passage x u hi shut (Matrix.rounds e e.lane x k j n) shut := by
  induction n generalizing k j with
  | zero => exact last
  | succ n ih => exact ((low e x k j).append (high e x k j)).append ih

private theorem branch : Quiet (Matrix.choices (S.prog.env t) c (params t) b ++
    offsets c (words c p.ℓ) b) := by
  unfold Matrix.choices Matrix.prior
  split <;> simp [offsets]

theorem Passage.work (won : lead f t=(S.prog.env t).lane) :
    Passage t.2.1.val u hi cleared (Matrix.working c p f t b) shut := by
  unfold Matrix.working visit
  unfold lead at won
  rw [won]
  obtain ⟨h,tail⟩ := Quiet.append.mp (Corr.Fix.Guard.rest (c:=c) (p:=p) (t:=t))
  obtain ⟨_,z⟩ := Quiet.cons.mp tail
  obtain ⟨y,offs⟩ := Quiet.append.mp (branch (c:=c) (t:=t) (p:=p) (b:=b))
  refine Passage.append (Passage.append ?_ (.quiet ?_)) (.quiet z)
  · exact (((Passage.quiet h).append (.quiet y)).append (.quiet offs)).append (initial.append middle)
  simp [Matrix.pickup]

end Lachesis.FA4SplitContext.Soft.Order.Route
#print axioms Lachesis.FA4SplitContext.Soft.Order.Route.Passage.work
