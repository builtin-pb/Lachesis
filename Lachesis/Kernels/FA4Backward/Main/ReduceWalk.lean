import Kernels.FA4Backward.Main.ReduceStrips

/-! # Warpgroup zero

An iteration waits for the next dQ fragment, releases the tensor
storage to the multiply issuer and sends the fragment to eight bulk
reductions in strip order. The log describes the actual operations,
including the chosen values of both register transfers, with one such
description for each tile in the host's query interval.
-/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 550000
set_option maxRecDepth 24576

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop}
  {log : List Record}

def iteration (D : Setup S) (t : S.Thread) (i : Nat) :=
  loadActs t i ++ retire D t ++ strips D t i 0 8

def iterations (D : Setup S) (t : S.Thread) (i k : Nat) :=
  (List.range' i k).flatMap (iteration D t)

def trailer (t : S.Thread) :=
  gate (warp t = 0) [fixed (wait 0)] ++
    [arrive4 t 3159,fixed (wait 0),.barrier t 3161 ⟨5,by decide⟩ 416 false,fixed exitRecord]

def program (D : Setup S) (t : S.Thread) :=
  start t ++ (iterations D t 0 (work D t) ++ trailer t)

inductive Collected (D : Setup S) (t : S.Thread) : Nat → Nat → List Record → Prop
  | initial (l : List Record) : Collected D t 0 (roleSlot t+1+3) l
  | more {i m : Nat} {l : List Record} {m' : Nat} {l' : List Record} (prev : Collected D t i m l)
      (p : Fragment) (a u v w y : Told)
      (staged : Staged D t i p (m+5) (retireLog D t (m+2) u v w y (readLog t i m p a l))
        8 m' l') : Collected D t (i+1) m' l'

def exitLog (t : S.Thread) (m : Nat) (u v : Told) (log : List Record) :=
  exitRecord :: sync t (m+1) 3161 5 false v (counted t ⟨5,by decide⟩ 416 false v)
    (ArgOk 5 v.ins) :: wait 0 :: sync4 t m 3159 u ::
    (if warp t = 0 then wait 0 :: log else log)

def finish (D : Setup S) (t : S.Thread) (rs : List Record) :=
  ∃ m l u v, Collected D t (work D t) m l ∧ rs = exitLog t m u v l

theorem step (h : Active D t) (hw : warp t < 4) (hi : i < work D t)
    (prev : Collected D t i m log)
    (cont : ∀ m' l', Collected D t (i+1) m' l' →
      (script t done).Walk t (round 2) n 3151 m' (frame D t i) f l') :
    (script t done).Walk t (round 2) (n+231) 2938 m (frame D t i)
      (iteration D t i++f) log := by
  rw [iteration,List.append_assoc,List.append_assoc]
  refine reads (n:=n+195) h ?_
  intro p a
  refine retired (n:=n+184) h ?_
  intro u v w y
  refine locate (n:=n+176) h hi ?_
  refine packets (n:=n) h hw hi ?_
  intro m' l' staged
  exact cont m' l' (.more prev p a u v w y staged)

theorem advance (h : Active D t) (len : i+k+1 = work D t)
    (again : k ≠ 0 → (script t done).Walk t (round 2) n 2938 m (frame D t (i+1)) f log)
    (end' : k = 0 → (script t done).Walk t (round 2) n 3156 m [(2689,warp t)] f log) :
    (script t done).Walk t (round 2) (n+5) 3151 m (frame D t i) f log := by
  have ub := h.tiles.2
  have next : AluOp.apply (.add 32) [counter D t i,1] = counter D t (i+1)%2^32 := by
    rw [a_add]
    unfold counter
    omega
  have more : AluOp.apply (.setp .ne 32 false) [counter D t (i+1)%2^32,0] = ind (k ≠ 0) := by
    rw [a_ne]
    unfold counter ind
    split <;> split <;> omega
  have row : AluOp.apply (.add 32) [tile D t i,1] = tile D t (i+1) := by
    have lo := tile_lt (D:=D) (t:=t) (i:=i) (by omega)
    have hi := (Layout.widths D.inv.sizes).2.2.2.1
    rw [a_add]
    unfold tile at *
    omega
  refine Go.alu h.text rfl rfl rfl rfl rfl next ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl more ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl row ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd i) ?_
  by_cases ok : k = 0
  · refine Go.past h.text rfl rfl (w:=ind (k ≠ 0)) rfl (by simp [ok]) ?_
    exact Go.sel (b':=[(2689,warp t)]) ⟨rfl,True.intro⟩ (end' ok)
  refine Go.taken h.text rfl rfl (w:=ind (k ≠ 0)) rfl (by simp [ok]) ?_
  have keep : counter D t (i+1)%2^32 = counter D t (i+1) :=
    Nat.mod_eq_of_lt (by unfold counter; omega)
  rw [keep]
  refine Go.sel (b':=frame D t (i+1)) ?_ (again ok)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem leave (h : Active D t) (prev : Collected D t (work D t) m log) :
    (script t (finish D t)).Walk t (round 2) 8 3156 m [(2689,warp t)] (trailer t) log := by
  have tail : (script t (finish D t)).Walk t (round 2) 5 3159 m
      [(2964,ind (warp t ≠ 0)),(2689,warp t)]
      [arrive4 t 3159,fixed (wait 0),.barrier t 3161 ⟨5,by decide⟩ 416 false,fixed exitRecord]
      (if warp t = 0 then wait 0::log else log) := by
    refine barrier h rfl rfl rfl ?_
    intro u
    refine h.groupRead rfl rfl ?_
    refine barrier h rfl rfl rfl ?_
    intro v
    exact last (k:=2) h ⟨m,log,u,v,prev,rfl⟩
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.warp_ne (p:=0) (by decide)) ?_
  unfold trailer gate
  by_cases ok : warp t = 0
  · rw [ite_eq_left ok] at tail ⊢
    refine Go.past h.text rfl rfl (w:=ind (warp t ≠ 0)) rfl (by simp [ok]) ?_
    exact h.groupRead rfl rfl tail
  rw [ite_eq_right ok] at tail ⊢
  refine Go.taken h.text rfl rfl (w:=ind (warp t ≠ 0)) rfl (by simp [ok]) ?_
  exact tail.mono (by decide)

theorem loop (h : Active D t) (hw : warp t < 4) (len : i+k+1 = work D t)
    (prev : Collected D t i m log) :
    (script t (finish D t)).Walk t (round 2) (8+236*(k+1)) 2938 m (frame D t i)
      (iterations D t i (k+1) ++ trailer t) log := by
  induction k using Nat.strong_induction_on generalizing i m log with
  | ind k ih =>
    have iter : iterations D t i (k+1) = iteration D t i ++ iterations D t (i+1) k := by
      simp only [iterations,List.range'_succ,List.flatMap_cons]
    rw [iter,List.append_assoc,show 8+236*(k+1) = 8+236*k+5+231 by omega]
    refine step h hw (by omega) prev ?_
    intro m' l' passed
    refine advance h len ?_ ?_
    · intro ne
      obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
      exact ih q (by omega) (i:=i+1) (by omega) passed
    intro eq
    subst k
    rw [show i+1 = work D t by omega] at passed
    exact leave h passed

theorem walk (h : Active D t) (hw : warp t < 4) :
    Body D t (8+236*work D t+58) 2880 (program D t) (finish D t) := by
  intro l
  unfold program
  refine Span.run (n:=8+236*work D t+49) (broadcast h hw) ?_
  intro l'
  refine Span.run (n:=8+236*work D t+19) (g:=[]) (interval h) ?_
  intro l''
  refine Span.run (n:=8+236*work D t) (g:=[]) (setup h hw) ?_
  intro l'''
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h.tiles.1.ne'
  rw [hk]
  exact loop h hw (i:=0) (k:=k) (by omega) (.initial l''')

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.walk
