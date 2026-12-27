import Kernels.GatedDelta.LoaderRing

/-! # Return all nine input stages before the warp leaves -/

namespace Lachesis.GatedDelta.Loader
open Front Flow

def rings (z : Nat) : Regs :=
  [(6459,par .query z),(6460,z%2),(6461,z%4),(6462,par .key z),(6463,z%3),(6464,par .value z)]

def returned (c : Nat) (x : Channel) (z : Nat) (q : Tree) :=
  Tree.wait c (x.word true z) (z/x.depth) q

def drain (c z : Nat) : Tree :=
  returned c .query z <| returned c .query (z+1) <|
  returned c .key z <| returned c .key (z+1) <| returned c .key (z+2) <| returned c .key (z+3) <|
  returned c .value z <| returned c .value (z+1) <| returned c .value (z+2) Tree.quit

theorem projected (c z i : Nat) :
    Tree.Projects (drain c z) ((Protocol.drain 9).map fun a => a.op i z) := by
  let pr : Tree.Projects Tree.quit [] := Tree.Projects.silent rfl .done
  have next {q : Tree} {ops : List MbOp} (x : Channel) (u : Nat)
      (h : Tree.Projects q ops) :
      Tree.Projects (returned c x u q) (.wait (x.word true u) (u/x.depth) :: ops) :=
    Tree.Projects.ask (rest := ops) (fun _ _ _ => h)
  exact next .query z (next .query (z+1)
    (next .key z (next .key (z+1) (next .key (z+2) (next .key (z+3)
    (next .value z (next .value (z+1) (next .value (z+2) pr))))))))

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m : Nat}

set_option maxHeartbeats 800000 in
theorem drained (h : Setup k d) (hw : wp t = 9) (z : Nat) :
    Walk (env k d t) (n+70) 6358 m (rings z ++ [(95,1024),(101,wp t)]) (drain t.1 z) := by
  refine await h .query z (r := 7240) (s := 6460) (p := 6459)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine advance h .query z (r := 7244) (s := 6460) (p := 6459) (u := 7246) (a := 7247) (v := 7248)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine await h .query (z+1) (r := 7249) (s := 7246) (p := 7248)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine await h .key z (r := 7253) (s := 6461) (p := 6462)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine advance h .key z (r := 7257) (s := 6461) (p := 6462) (u := 7259) (a := 7260) (v := 7261)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine await h .key (z+1) (r := 7262) (s := 7259) (p := 7261)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine advance h .key (z+1) (r := 7266) (s := 7259) (p := 7261) (u := 7268) (a := 7269) (v := 7270)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine await h .key (z+2) (r := 7271) (s := 7268) (p := 7270)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine advance h .key (z+2) (r := 7275) (s := 7268) (p := 7270) (u := 7277) (a := 7278) (v := 7279)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine await h .key (z+3) (r := 7280) (s := 7277) (p := 7279)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine await h .value z (r := 7284) (s := 6463) (p := 6464)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine advance h .value z (r := 7288) (s := 6463) (p := 6464) (u := 7290) (a := 7291) (v := 7292)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine await h .value (z+1) (r := 7293) (s := 7290) (p := 7292)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine advance h .value (z+1) (r := 7297) (s := 7290) (p := 7292) (u := 7299) (a := 7300) (v := 7301)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine await h .value (z+2) (r := 7302) (s := 7299) (p := 7301)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  exact Walk.leave h (by omega) rfl

end Lachesis.GatedDelta.Loader
#print axioms Lachesis.GatedDelta.Loader.drained
