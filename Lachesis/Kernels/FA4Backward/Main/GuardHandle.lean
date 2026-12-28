import Kernels.FA4Backward.Main.GuardWrite

/-! # Publication and lifetime of each allocation handle

A read is downstream of its first barrier-five arrival and wait.
Use the allocation record to identify the sole writer even if
execution has not advanced through that barrier. -/

namespace Lachesis.Backward.Main.Guard
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

variable
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (prot : (plan D H pos).Protocol Word.mode H.X)

def Publisher (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (c : Nat) (e : H.E) :=
  ∃ t, Active D t ∧ block t = c ∧ tid t = 384 ∧
    ∀ name : H.E → Name S.Thread Place,
      (∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name)) →
      name e = .own t (pos t (Forward.atTake D t)) (if c%2 = 0 then 6 else 3) 0

theorem Publisher.eq (a : Publisher D H pos c e) (b : Publisher D H pos c y) : e = y := by
  obtain ⟨t,h,ct,id,eq⟩ := a
  obtain ⟨u,hu,cu,iu,eu⟩ := b
  obtain rfl := Setup.thread_ext (h.launch.trans hu.launch.symm)
    (ct.trans cu.symm) (id.trans iu.symm)
  obtain ⟨name,inj,_,named,_⟩ := H.graph
  exact inj ((eq name named).trans (eu name named).symm)

open private Handle.source from Kernels.FA4Backward.Main.HandleAccess in
include emb all in
theorem handle_use (mem : l ∈ sharedBytes c 288 4) (ni : ¬H.X.IsInit e) (hit : H.X.In e l) :
    H.X.Data e ∧ H.X.originCta e = (1,c) ∧
    (H.X.Writes e → Publisher D H pos c e ∧ ∃ n, H.X.wv e = .num n) ∧
    (H.X.Reads e → ¬H.X.Writes e ∧ ∃ a, H.X.Writes a ∧ ¬H.X.IsInit a ∧
      H.X.Cause a e ∧ H.X.In a l) := by
  have ok : H.Sound := .inl all
  have p : Handle.Protected l := ⟨c,.inl mem⟩
  obtain ⟨t,h,i,k,y,r,st,ev,hr,hs,he,hl⟩ := Handle.source D ok p hit ni
  have orig := Life.origin h (e:=e) ⟨_,_,_,ev,.inl rfl⟩
  rcases Handle.possible ok h hr ⟨_,_,_,ev⟩ with clean|⟨m,g⟩|cut|⟨pc,m,w,b,_⟩
  · exact (clean.1 _ hs _ he _ hl p).elim
  · have grant : Handle.Grant H t i := ⟨m,r,hr,g,Handle.alloc_pass g hs he hl p⟩
    obtain ⟨hw,ix⟩ := Forward.grant_position (emb t h) ⟨_,_,_,ev⟩ grant
    obtain ⟨ct,lead,stage,⟨n,rfl⟩,name⟩ := handle_stage grant ev mem hl
    have id : tid t = 384 := by unfold warp at hw; unfold lane at lead; omega
    rw [ct] at orig
    refine ⟨Data.write ev,orig,fun _ => ⟨⟨t,h,ct,id,?_⟩,n,by simp [wv,acc?,ev]⟩,?_⟩
    · rw [← ix,← stage]; exact name
    simp [Exec.Reads,acc?,ev,Op.reads]
  · obtain ⟨v,hv⟩ := cut.read
    rw [Option.some.inj (hr.symm.trans hv)] at hs
    obtain rfl := Handle.handle_own hs he
    have same : block t = c := by
      obtain ⟨_,_,rfl⟩ := mem_sharedBytes.mp mem
      obtain ⟨_,_,eq⟩ := mem_sharedBytes.mp hl
      simp [sm_eq] at eq
      exact eq.1
    obtain ⟨n,j,eq,hy⟩ := H.own ev
    obtain rfl : n = i := (Prod.mk.inj eq).2.symm
    obtain rfl : k = 0 := by cases k <;> simp [ownAt,hv,handleRead] at hy ⊢
    have no : ¬H.X.Writes e := by simp [Writes,acc?,ev,Op.writes]
    obtain ⟨_,_,_,lt,_,vis⟩ := cut.grant
    obtain ⟨a,wa,na,before,atA⟩ := (Handle.census D ok).published D h.launch ev lt vis
    rw [same] at orig atA
    exact ⟨Data.read ev,orig,fun bad => (no bad).elim,fun _ =>
      ⟨no,a,wa,na,before,atA _ mem⟩⟩
  exact (Handle.bar_handle h b hs he (.inl mem) hl).elim

include emb all in
theorem handle {done : Prop} (mem : l ∈ sharedBytes c 288 4) :
    H.X.Protected l done := by
  have view := fun {e : H.E} => handle_use (e:=e) emb all mem
  refine Protected.of_data (T:=fun e => ¬H.X.IsInit e ∧ H.X.In e l ∧ H.X.IsMemOp e)
    H.ok (fun ni hm hit => ⟨ni,hit,hm⟩) ?_ (fun h => (view h.1 h.2.1).1) ?_ ?_ ?_ ?_
  · intro w e _ _ ini hit
    obtain ⟨j,hj,rfl⟩ := mem_sharedBytes.mp mem
    exact Port.unused (mem_sharedBytes.mpr ⟨j,show j < 8 by omega,rfl⟩) ini hit
  · intro e h _
    have orig := (view h.1 h.2.1).2.1
    obtain ⟨_,_,rfl⟩ := mem_sharedBytes.mp mem
    rw [Life.home_shared,orig]
  · intro e h wr
    exact ((view h.1 h.2.1).2.2.1 wr).2
  · intro e x he hx _ _ wr ne _
    have a := ((view he.1 he.2.1).2.2.1 wr).1
    by_cases wx : H.X.Writes x
    · exact (ne (a.eq ((view hx.1 hx.2.1).2.2.1 wx).1)).elim
    have rx : H.X.Reads x := Or.resolve_right hx.2.2 wx
    obtain ⟨_,b,wb,nb,before,hb⟩ := (view hx.1 hx.2.1).2.2.2 rx
    rw [a.eq ((view nb hb).2.2.1 wb).1]
    exact .inl before
  intro e h _ rd
  obtain ⟨no,b,wb,nb,before,hb⟩ := (view h.1 h.2.1).2.2.2 rd
  exact ⟨b,⟨nb,hb,.inr wb⟩,wb,hb,fun eq => no (eq ▸ wb),before⟩

end Lachesis.Backward.Main.Guard
#print axioms Lachesis.Backward.Main.Guard.handle
