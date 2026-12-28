import Kernels.FA4Backward.Main.ChunksScore
import Kernels.FA4Backward.Main.ChunksKV
import Kernels.FA4Backward.Main.ChunksQ

/-! # The ten groups on the issuing warp

An endpoint is the PC just after the eighth issue. The three
broadcasts of a matrix triple take three meetings. A score or dK/dV
bundle takes one more for election. A dQ bundle takes eight elections
and no broadcasts. Only the first three sites save a triple for reuse.
-/

namespace Lachesis.Backward.Main.Bundle
open Front Setup Script Lachesis.Flow Chunks
open FA4Causal (descK)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {v q first : Nat} {b : Regs}

def a1280 (D : Setup S) (t : S.Thread) (q : Nat) := dq D t 0 q
def a1507 (D : Setup S) (t : S.Thread) (q : Nat) := dq D t 1 q

theorem s1280 (h : Active D t) (he : block t%2 = 0) (hq : q < 2)
    (hb : Live 874 b) (args : Keeps b (dqArgs 0 q)) :
    Span t 1167 1269 v v b b 8 (a1280 D t q) := by
  intro n m log f done cont
  exact half (loop:=0) h he (by decide) hq hb args cont

theorem s1507 (h : Active D t) (he : block t%2 = 0) (hq : q < 2)
    (hb : Live 1033 b) (args : Keeps b (dqArgs 1 q)) :
    Span t 1394 1496 v v b b 8 (a1507 D t q) := by
  intro n m log f done cont
  exact half (loop:=1) h he (by decide) hq hb args cont

def r944 := scoreRegs 787 17408 1024 0
def r1018 := scoreRegs 860 50176 115712 256
def r1063 := kvRegs 921 0 82944

def a887 (D : Setup S) (t : S.Thread) : List Act :=
  .broadcast 784 (descK 17408) :: .broadcast 785 (descK 1024) :: .broadcast 786 0 ::
    score D t 787 17408 1024 0

theorem s887 (h : Active D t) (he : block t%2 = 0)
    (hb : Live 665 b) (args : Keeps b [(32,1024),(661,0)]) :
    Span t 776 833 v v b (r944 ++ b) 4 (a887 D t) := by
  have live : Live 679 (r944 ++ b) :=
    extend hb (by decide) rfl rfl (by trivial)
  have src : Keeps (r944 ++ b) (scoreArgs 787 17408 1024 0) :=
    ⟨args.2.1,rfl,rfl,rfl,True.intro⟩
  have tail : Span _ _ _ _ _ _ _ _ _ := scores (v:=v) h he (.inl ⟨rfl,rfl⟩)
    (.inl rfl) (.inl rfl) (.inl rfl) live src
  intro n m log f done cont
  refine expose hb args ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (score_start (o:=17408) (by decide)) ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (score_start (o:=1024) (by decide)) ?_
  refine announce h rfl rfl rfl (by rw [descK,FA4Causal.adr_eq]; decide) ?_
  intro _
  refine announce h rfl rfl rfl (by rw [descK,FA4Causal.adr_eq]; decide) ?_
  intro _
  refine announce h rfl rfl rfl (by decide) ?_
  intro _
  exact Go.sel (retain hb args 14 rfl rfl (by trivial)) (Span.run (n:=n) (@tail) cont)

def a960 (D : Setup S) (t : S.Thread) : List Act :=
  .broadcast 856 (descK 50176) :: .broadcast 857 (descK 115712) :: .broadcast 859 256 ::
    score D t 860 50176 115712 256

theorem s960 (h : Active D t) (he : block t%2 = 0)
    (hb : Live 704 b) (args : Keeps b [(32,1024),(700,0)]) :
    Span t 848 906 v v b (r1018 ++ b) 4 (a960 D t) := by
  have live : Live 719 (r1018 ++ b) :=
    extend hb (by decide) rfl rfl (by trivial)
  have src : Keeps (r1018 ++ b) (scoreArgs 860 50176 115712 256) :=
    ⟨args.2.1,rfl,rfl,rfl,True.intro⟩
  have tail : Span _ _ _ _ _ _ _ _ _ := scores (v:=v) h he (.inr (.inl ⟨rfl,rfl⟩))
    (.inr rfl) (.inr rfl) (.inr rfl) live src
  intro n m log f done cont
  refine expose hb args ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (score_start (o:=50176) (by decide)) ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (score_start (o:=115712) (by decide)) ?_
  refine announce h rfl rfl rfl (by rw [descK,FA4Causal.adr_eq]; decide) ?_
  intro _
  refine announce h rfl rfl rfl (by rw [descK,FA4Causal.adr_eq]; decide) ?_
  intro _
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine announce h rfl rfl rfl (by decide) ?_
  intro _
  exact Go.sel (retain hb args 15 rfl rfl (by trivial)) (Span.run (n:=n) (@tail) cont)

def a1026 (D : Setup S) (t : S.Thread) : List Act :=
  .broadcast 917 0 :: .broadcast 918 ((1024+82944)/16) :: .broadcast 920 128 ::
    kv D t 921 0 82944 0

theorem s1026 (h : Active D t) (he : block t%2 = 0)
    (hb : Live 738 b) (args : Keeps b [(32,1024),(736,0)]) :
    Span t 914 951 v v b (r1063 ++ b) 4 (a1026 D t) := by
  have live : Live 748 (r1063 ++ b) :=
    extend hb (by decide) rfl rfl (by trivial)
  have src : Keeps (r1063 ++ b) (kvArgs 921 0 82944 0) :=
    ⟨args.2.1,rfl,rfl,rfl,True.intro⟩
  have tail : Span _ _ _ _ _ _ _ _ _ := packed (v:=v) h he (.inl ⟨rfl,rfl,rfl⟩)
    (.inl rfl) (.inl rfl) (by decide) live src
  intro n m log f done cont
  refine expose hb args ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine announce h rfl rfl rfl (by decide) ?_
  intro _
  refine announce h rfl rfl rfl (by decide) ?_
  intro _
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine announce h rfl rfl rfl (by decide) ?_
  intro _
  exact Go.sel (retain hb args 10 rfl rfl (by trivial)) (Span.run (n:=n) (@tail) cont)

/-! ## Reusing the saved register triples in the loop -/

def a1117 (D : Setup S) (t : S.Thread) := score D t 1006 17408 1024 0
def a1210 (D : Setup S) (t : S.Thread) := score D t 1109 50176 115712 256
def a1404 (D : Setup S) (t : S.Thread) := kv D t 1292 0 82944 1

theorem s1117 (h : Active D t) (he : block t%2 = 0)
    (hb : Live 803 b) (args : Keeps b r944) :
    Span t 1005 1052 v v b b 1 (a1117 D t) := by
  have live : Live 804 ([(803,0)] ++ b) :=
    extend hb (by decide) rfl rfl (by trivial)
  have src : Keeps ([(803,0)] ++ b) (scoreArgs 1006 17408 1024 0) := ⟨rfl,args⟩
  have tail : Span _ _ _ _ _ _ _ _ _ := scores (v:=v) h he (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    (.inl rfl) (.inl rfl) (.inl rfl) live src
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Span.run (n:=n) (@tail) ?_
  intro l
  exact Go.sel (restore hb (args:=[]) True.intro 1 rfl rfl) (cont l)

theorem s1210 (h : Active D t) (he : block t%2 = 0)
    (hb : Live 850 b) (args : Keeps b r1018) :
    Span t 1108 1155 v v b b 1 (a1210 D t) := by
  have live : Live 851 ([(850,0)] ++ b) :=
    extend hb (by decide) rfl rfl (by trivial)
  have src : Keeps ([(850,0)] ++ b) (scoreArgs 1109 50176 115712 256) := ⟨rfl,args⟩
  have tail : Span _ _ _ _ _ _ _ _ _ := scores (v:=v) h he (.inr (.inr (.inr ⟨rfl,rfl⟩)))
    (.inr rfl) (.inr rfl) (.inr rfl) live src
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Span.run (n:=n) (@tail) ?_
  intro l
  exact Go.sel (restore hb (args:=[]) True.intro 1 rfl rfl) (cont l)

theorem s1404 (h : Active D t) (he : block t%2 = 0)
    (hb : Live 978 b) (args : Keeps b r1063) :
    Span t 1291 1322 v v b b 1 (a1404 D t) := by
  have live : Live 979 ([(978,1)] ++ b) :=
    extend hb (by decide) rfl rfl (by trivial)
  have src : Keeps ([(978,1)] ++ b) (kvArgs 1292 0 82944 1) := ⟨rfl,args⟩
  have tail : Span _ _ _ _ _ _ _ _ _ := packed (v:=v) h he (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))
    (.inl rfl) (.inl rfl) (by decide) live src
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Span.run (n:=n) (@tail) ?_
  intro l
  exact Go.sel (restore hb (args:=[]) True.intro 1 rfl rfl) (cont l)

/-! ## dK inside the loop and on the last query tile -/

def aK (D : Setup S) (t : S.Thread) (p first : Nat) : List Act :=
  .broadcast (p+1) 256 :: .broadcast (p+2) ((1024+99328)/16) ::
    .broadcast (p+4) 384 :: kv D t (p+5) 256 99328 first

private theorem keys {p d : Nat} (h : Active D t) (he : block t%2 = 0)
    (sites : p = 1065 ∧ d = 827 ∨ p = 1341 ∧ d = 1000) (small : first < 2)
    (hb : Live d b) (args : Keeps b [(766,first),(789,(1024+99328)/16)]) :
    Span t p (p+35) v v b b 4 (aK D t p first) := by
  let save := kvRegs (p+5) 256 99328
  have live : Live (d+8) (save ++ b) := by
    refine extend hb (by omega) ?_ ?_ ?_ <;>
      rcases sites with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> trivial
  have src : Keeps (save ++ b) (kvArgs (p+5) 256 99328 first) := by
    rcases sites with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      exact ⟨args.1,rfl,rfl,rfl,True.intro⟩
  have tail : Span _ _ _ _ _ _ _ _ _ := packed (p:=p+5) (d:=d+8) (v:=v) (first:=first) h he
    (by omega) (.inr rfl) (.inr rfl) small live src
  intro n m log f done cont
  refine expose hb args ?_
  rcases sites with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine announce h rfl rfl rfl (by decide) ?_
    intro _
    refine announce h rfl rfl rfl (by decide) ?_
    intro _
    refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine announce h rfl rfl rfl (by decide) ?_
    intro _
    refine Go.sel (retain hb args 8 rfl rfl ?_) (Span.run (n:=n) (@tail) ?_)
    · trivial
    intro l
    exact Go.sel (restore hb (args:=[]) True.intro 3 rfl rfl) (cont l)

theorem s1172 (h : Active D t) (he : block t%2 = 0) (small : first < 2)
    (hb : Live 827 b) (args : Keeps b [(766,first),(789,(1024+99328)/16)]) :
    Span t 1065 1100 v v b b 4 (aK D t 1065 first) := by
  intro n m log f done cont
  exact keys (p:=1065) h he (.inl ⟨rfl,rfl⟩) small hb args cont

theorem s1454 (h : Active D t) (he : block t%2 = 0) (small : first < 2)
    (hb : Live 1000 b) (args : Keeps b [(766,first),(789,(1024+99328)/16)]) :
    Span t 1341 1376 v v b b 4 (aK D t 1341 first) := by
  intro n m log f done cont
  exact keys (p:=1341) h he (.inr ⟨rfl,rfl⟩) small hb args cont

/-! ## The projection seen by the warp-control proof

The local MMA action has no point. In particular this projection is
independent of both the elected lane and the dK initial predicate. -/

theorem eight_points (D : Setup S) (t : S.Thread) (p : Nat) (xs : Nat → Product t) :
    (eight D t p xs).filterMap point = [.check p 0] := by
  by_cases h : lane t = leader D t <;>
    simp only [eight,picked,gate,h,↓reduceIte] <;> rfl

theorem dq_points (D : Setup S) (t : S.Thread) (loop q : Nat) :
    (dq D t loop q).filterMap point =
      (List.range 8).map (fun i => Point.check (dqPc loop i) 0) := by
  suffices ∀ l : List Nat, (l.flatMap (dqIssue D t loop q)).filterMap point =
    l.map (fun i => Point.check (dqPc loop i) 0) from this _
  intro l
  induction l with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,List.filterMap_append,ih,List.map_cons]
    by_cases h : lane t = leader D t <;>
      simp only [dqIssue,picked,gate,h,↓reduceIte] <;> rfl

end Lachesis.Backward.Main.Bundle
