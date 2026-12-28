import Kernels.FA4SplitContext.PrepareStop

/-! # Prepare cannot be the first stalled grid

A lane with a pending instruction has reached a rank that some
peer has not. The least such rank is impossible. Every peer has
either finished or reached a rank at least as large. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {m n i j k : Nat}
  {x : Entry Location} {y : Ev Location} {z : State}

theorem reached_wait {P : Path H t z} (ht : t.1.val=0) (hm : m<11)
    (mark : Marks P i x) (id : x.pc = site m)
    (vis : ∀ j < i, ∀ k, H.Posted t j k)
    (sent : AtWarp H t m) (bound : n ≤ 2*m+1)
    (cta : 2*m+1 ≤ n → AtBar H t m) : Reached H t n := by
  intro u hu
  rcases lt_trichotomy u m with lt|rfl|gt
  · have phase := prior_site ht mark vis hu ((site_order u hu m hm lt).trans_eq id.symm)
    exact ⟨fun _ => phase.1,fun _ => phase.2⟩
  · exact ⟨fun _ => sent,fun le _ => cta le⟩
  exact ⟨fun _ => by omega,fun _ => by omega⟩

variable {σ : Stall c S p f a} {b : σ.E}

theorem halt (round : σ.Round 0) (ht : t.1.val=0) (wait : σ.Waiting t b) :
    ∃ n, Reached σ.H t n ∧ ¬∀ u : S.Thread, u.1.val=0 → Reached σ.H u n := by
  obtain ⟨_,⟨P⟩⟩ := path σ.H ht
  obtain ⟨i,k,j,o,x,m,r,ev,hr,hit,block,mark,role,shape,one,hm⟩ := waiting_site σ ht P wait
  obtain ⟨⟨v,arrival⟩,stage⟩ := wait_stage ht role shape one hit block
  have before : ∀ j < i, ∀ k, σ.H.Posted t j k :=
    fun _ lt _ => σ.before wait.1 ev (.inl lt)
  have posted : σ.H.Posted t i 0 := σ.before wait.1 ev (.inr ⟨rfl,by
    rcases stage with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide⟩)
  have sent : AtWarp σ.H t m := by
    obtain ⟨w,hw⟩ := posted (j:=1) (x:=.acc ⟨[(S.prog.env t).meet full m],
      .rmw .weak .rendezvousArrive none v⟩) (by rw [ownAt,hr]; exact arrival)
    exact ⟨w,_,_,_,_,hw⟩
  have blocked := round.blocked t ht b wait
  rcases stage with ⟨rfl,v,rfl⟩|⟨rfl,u,rfl⟩
  · refine ⟨2*m,reached_wait ht hm mark (role.pc one) before sent (by omega) (by intro; omega),?_⟩
    intro all
    apply σ.meet_answer (instances σ.H) ht blocked ev
    intro u same _ _
    exact (all u ((congrArg Fin.val same).trans ht) m hm).1 le_rfl
  have arrived : AtBar σ.H t m :=
    ⟨i,u,hr,posted,σ.before wait.1 ev (.inr ⟨rfl,by decide⟩)⟩
  have num := ordinal σ.frame ht hm hr posted
  refine ⟨2*m+1,reached_wait ht hm mark (role.pc one) before sent le_rfl (fun _ => arrived),?_⟩
  intro all
  apply σ.bar_answer (barriers σ.H) ht blocked wait.1 hr ev
  intro w same _
  have hw := (congrArg Fin.val same).trans ht
  obtain ⟨j,b',rec,post,send⟩ := (all w hw m hm).2 le_rfl (by omega)
  have id := ordinal σ.frame hw hm rec post
  exact ⟨j,m,site m,b',rec,send,by omega⟩

theorem no_stall (round : σ.Round 0) : False := by
  classical
  have missing : ∃ n, ¬∀ u : S.Thread, u.1.val=0 → Reached σ.H u n := by
    obtain ⟨t,ht,b,wait⟩ := round.pending
    obtain ⟨n,_,h⟩ := halt round ht wait
    exact ⟨n,h⟩
  apply Nat.find_spec missing
  intro t ht
  rcases round.peers t ht with ex|⟨b,wait⟩
  · exact reached_exit σ.frame ht ex _
  obtain ⟨n,reach,no⟩ := halt round ht wait
  exact reach.lower (Nat.find_min' missing no)

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.no_stall
