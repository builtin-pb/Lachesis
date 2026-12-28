import Kernels.FA4SplitContext.CopyClassOrigin

/-! # Loader records that cannot open a K/V stage or start any copy -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Bank
open Front Flow Prepare Tile Loader Strip
open Dispatch (Location Record)
variable {e : Env Reg Location} {pc n v j a k b t h : Nat} {x y z w : List Location}

def Wanted (r : Record) : Prop :=
  r.unit ≠ [] ∨ ∃ x o n tx v, 32≤o ∧ o<64 ∧
    Ev.acc ⟨shared x o 8,.rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v⟩
      ∈ r.own.flatten

def Plain (s : Entry Location) : Prop :=
  ∀ ⦃m r⦄, s.shape m r → ¬Wanted r

namespace Plain

@[simp] theorem load : Plain (read pc x v) := by
  rintro _ _ ⟨_,rfl⟩; simp [Wanted]

@[simp] theorem twin : Plain (twins pc x y v j) := by
  rintro _ _ ⟨_,_,rfl⟩; simp [Wanted]

@[simp] theorem quad : Plain (Prepare.read4 pc x y z w v j a k) := by
  rintro _ _ ⟨_,_,_,_,rfl⟩; simp [Wanted]

@[simp] theorem wait {odd} : Plain (observe pc x odd) := by
  rintro _ _ ⟨_,_,rfl⟩; simp [Wanted]

theorem arrive (hi : j<32 ∨ 64≤j) : Plain (release pc (shared t j 8) n) := by
  rintro _ _ ⟨_,rfl⟩ (no|⟨x,o,n,tx,v,lo,lim,hit⟩)
  · exact no rfl
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton,
    Ev.acc.injEq,Access.mk.injEq] at hit
  have same := Corr.Fix.shared_offset hit.1
  omega

@[simp] theorem endStep : Plain Tile.leave := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem fence {op} : Plain (fenceAt pc op) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem meeting {g} : Plain (exchange e pc g) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,Wanted]

@[simp] theorem wg {l} : Plain (Tile.adjust e pc l) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,Wanted]

@[simp] theorem bar : Plain (Prepare.barrier e pc) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;>
    simp [StepOut.fail,syncEvs,barEvs,meetEv,Wanted]

@[simp] theorem sync : Plain (warpSync e pc) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,Wanted]

@[simp] theorem waitStart : Plain Tile.start := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem init : Plain (initFence pc) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem commit : Plain (Loader.mark pc (.commitGroup true)) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem readers : Plain (Loader.mark pc (.asyncWait (.groupRead 0))) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem seed {D} : Plain (Tile.seed pc D b j) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem edit {c kl field} : Plain (Tile.edit pc x c kl b field) := by
  rintro _ _ ⟨_,_,rfl,_⟩; simp [Wanted]

end Plain
variable {S : Launches} {c : FA4SplitContext.Call} {p f : Launched} {t : S.Thread}
  {e : Env Reg Location} {winner : Fin 32} {k fk : KLaunch}
  {pc x r h n top i j b prev tx : Nat} {ls : List Location}
  {es xs : List (Entry Location)} {y : Entry Location}

def Clears (es : List (Entry Location)) := ∀ y ∈ es, Plain y

namespace Clears

@[simp] theorem nil : Clears [] := by simp [Clears]
@[simp] theorem cons : Clears (y::xs) ↔ Plain y ∧ Clears xs := by simp [Clears]
@[simp] theorem append : Clears (es++xs) ↔ Clears es ∧ Clears xs := List.forall_mem_append

theorem scan : Clears (loader_scan (S.prog.env t) c (words c p.ℓ) (params t)) := by
  unfold loader_scan loads fetch requestCount
  dsimp only
  split <;> split <;> simp [Tile.rounds]

set_option maxHeartbeats 1100000 in
theorem head : Clears (Loader.working c p f t b) := by
  unfold Loader.working Loader.opening
  rw [append,append]
  refine ⟨⟨?_,scan⟩,?_⟩
  · unfold loaderStart prepareSlot
    split <;> simp [arguments,prologue,copyMap,inPair]
  unfold Loader.choices Loader.prior
  split <;> simp

theorem change : Clears (changed e winner ls c k b prev) := by
  unfold changed Loader.group
  split_ifs <;> simp [replacements]

theorem tail : Clears (Loader.finish c e winner x j) := by
  have a := Plain.arrive (t:=x) (pc:=1306) (n:=0) (j:=2376) (by decide)
  have b := Plain.arrive (t:=x) (pc:=1313) (n:=0) (j:=264) (by decide)
  have d := Plain.arrive (t:=x) (pc:=1358) (n:=49152) (j:=8) (by decide)
  unfold Loader.finish byWinner drain rearm
  split <;> simp [a,b,d]

theorem loop (lose : winner≠e.lane) :
    Clears (moreKeys c k fk e winner x b h top n j r) := by
  induction n generalizing j r with
  | zero => simp [moreKeys]
  | succ n ih =>
    simp [moreKeys,issuePair,beginKV,keys,values,byWinner,lose,ih]

theorem lost {lo hi} (lose : winner≠e.lane) :
    Clears (copies e winner c k fk x b i h prev lo hi) := by
  have acquire : Clears (acquireAt (L:=Location) c x b prev) := by
    unfold acquireAt; split <;> simp
  simp [copies,beginKV,beginQ,keys,queries,values,byWinner,lose,acquire,loop lose]

theorem excluded (ht : t.1.val=1) (warp : t.2.2.val/32=14)
    (lose : ¬Editor S f t.2.1.val t) :
    Clears (Loader.active c p f t b) := by
  have no : ¬Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full) = (S.prog.env t).lane :=
    fun win => lose ⟨ht,rfl,warp,by rwa [warp] at win⟩
  simp [Loader.active,loadTile,Loader.segment,head,Loader.offsets,change,tail]
  exact lost no

end Clears
end Lachesis.FA4SplitContext.Tile.Loader.Bank
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Bank.Clears.excluded
