import Kernels.FA4Backward.Main.NamedOrder
import Kernels.FA4Backward.Main.NamedEvents
import Kernels.FA4Backward.Main.MeetingSafePass
import Kernels.FA4Backward.Main.Publish

/-! # A wait in the common path

The only waits before role dispatch are for a full warp and for one of
six cluster rounds. In both cases the thread has made its warp arrival,
even if it has not left that instruction. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Script Exec

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread} {a : Act}
  {m pc i j k : Nat} {v : Told} {f g : List Act}

private inductive Common (t : S.Thread) : Act → Prop where
  | start : Common t (fixed Entry.start)
  | fence : Common t (fixed initFence)
  | seed {p c} : Common t (fixed (Main.seed t p c))
  | broadcast {pc x : Nat} : Common t (.broadcast pc x)
  | elect {pc : Nat} : Common t (Main.elect t pc)
  | send {pc k : Nat} {o : Wr} : Common t (together t pc false (Main.send t k o))
  | recv {pc k : Nat} (lt : k < 1) (eq : pc = Cluster.code k+1) :
      Common t (together t pc false (Main.recv t k))
  | first : Common t (firstAction t)

private theorem append (l : ∀ a ∈ f, Common t a) (r : ∀ a ∈ g, Common t a) :
    ∀ a ∈ f++g, Common t a := by
  intro a ha; exact (List.mem_append.mp ha).elim (l a) (r a)

private theorem cons (x : Common t a) (l : ∀ b ∈ f, Common t b) :
    ∀ b ∈ a::f, Common t b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact x
  exact l _ hb

private theorem optional {p : Prop} [Decidable p] (l : ∀ a ∈ f, Common t a) :
    ∀ a ∈ gate p f, Common t a := by
  unfold gate
  split
  · exact l
  simp

private theorem chosen (l : ∀ a ∈ f, Common t a) :
    ∀ a ∈ picked D t pc f, Common t a :=
  cons Common.elect (optional l)

private theorem program (D : Setup S) (t : S.Thread) :
    ∀ b ∈ prologue D t ++ [firstAction t], Common t b := by
  have empty : ∀ a ∈ ([] : List Act), Common t a := by simp
  refine append (append ?_ (append ?_ ?_)) (cons Common.first empty)
  · exact cons Common.start (cons Common.broadcast (cons Common.broadcast
      (cons Common.broadcast empty)))
  · unfold loader
    split
    · exact cons Common.elect empty
    exact empty
  unfold Init.program
  repeat' first
    | refine append ?_ ?_
    | refine optional ?_
    | refine chosen ?_
    | refine cons ?_ ?_
    | exact empty
    | exact Common.fence
    | exact Common.send
    | exact Common.recv (by decide) (by decide)
    | exact Common.seed

def Await (σ : Stall S) (t : S.Thread) (k : Nat) : Prop :=
  ∃ b i v, σ.X.Blocked σ.D σ.G b ∧ σ.X.ev b = .own t (t,i) 2 (.acc ⟨[Cluster.word t k],
    .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩)

private theorem wait_stage {tail : List (List (Ev Place))}
    {b : Lachesis.Access Place Empty .thread}
    (len : tail.length ≤ 1)
    (atJ : ((sync t m pc 0 false v tail).own[k]?).bind (·[j]?) = some (.acc b))
    (block : b.2.blocks = true) :
    (k = 1 ∧ b = ⟨[(S.prog.env t).meet full m],
      .read .weak (.wait (.reached ((S.prog.env t).peers full))) (v.own 1)⟩) ∨
    (k = 2 ∧ Ev.acc b ∈ tail.flatten) := by
  unfold sync at atJ
  dsimp only at atJ
  split at atJ
  · rcases k with _|_|k
    · rcases j with _|_|j <;> simp [syncEvs,meetEv] at atJ
      subst b; cases block
    · cases j <;> simp [syncEvs] at atJ
      subst b; exact .inl ⟨rfl,rfl⟩
    change (tail[k]?).bind (·[j]?) = some (.acc b) at atJ
    obtain ⟨st,hs,hb⟩ := Option.bind_eq_some_iff.mp atJ
    have lk := (List.getElem?_eq_some_iff.mp hs).1
    exact .inr ⟨by omega,List.mem_flatten.mpr
      ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hb⟩⟩
  rcases k with _|_|k <;> rcases j with _|j <;> simp [meetEv] at atJ

theorem Pending.early (pending : Pending σ D t i) (h : Active D t)
    (le : i ≤ (prologue D t).length) :
    ∃ x, PointAt D t i x ∧ σ.H.Arrived t (slot D t i) ∧
      (σ.WarpWait t (slot D t i) ∨
        ∃ k < 1, line x = Cluster.code k+1 ∧ Await σ t k) := by
  obtain ⟨a,ha,b,wait,bad,j,k,n,y,r,ev,hr,atJ,sh⟩ := pending
  have common : Common t a := by
    apply program D t
    have eq : actions D t = (prologue D t ++ [firstAction t]) ++ role D t := by
      rw [actions,List.append_assoc]; rfl
    rw [eq,List.getElem?_append_left (by simp; omega)] at ha
    exact List.mem_of_getElem? ha
  have joined (x : Point) (pt : point a = some x) :
      PointAt D t i x ∧ σ.H.Arrived t (slot D t i) := by
    refine ⟨⟨le,a,ha,pt⟩,Meeting.current h wait ev hr atJ (List.mem_of_getElem? ha) sh ?_⟩
    change (point a).toList.length = 1
    rw [pt]; rfl
  have block := wait.1.2.1
  cases y <;> simp [blocks,acc?,ev] at block
  case acc z =>
    cases common with
    | start | seed | fence =>
      obtain ⟨rfl,_⟩ := sh
      have mem := Script.member atJ
      simp [Entry.start,Main.seed,initFence] at mem
      all_goals subst z; cases block
    | broadcast =>
      obtain ⟨_,rfl⟩ := sh
      have yes := joined _ rfl
      exact ⟨_,yes.1,yes.2,.inl (Stall.shuffle_wait wait bad ev hr atJ)⟩
    | elect | send | first | recv =>
      obtain ⟨⟨v,rfl⟩,_⟩ := sh
      have yes := joined _ rfl
      refine ⟨_,yes.1,yes.2,?_⟩
      rcases wait_stage (by first | exact le_refl _ | exact Nat.zero_le _) atJ block with
        ⟨rfl,rfl⟩|⟨rfl,rest⟩
      · exact .inl ⟨yes.2,b,j,_,bad,ev⟩
      all_goals simp [regJoin,send,recv] at rest
      all_goals subst z
      all_goals try cases block
      all_goals
        rw [Cluster.round_word h,Cluster.size h] at ev
        exact .inr ⟨_,by assumption,by assumption,b,j,_,bad,ev⟩

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.Pending.early
