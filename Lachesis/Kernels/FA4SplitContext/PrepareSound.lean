import Kernels.FA4SplitContext.PrepareRegular

/-! # The scheduler's event obligations in an admitted prefix -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {w : H.E}
  {i k : Nat} {y : Ev Location} {l : Location}

private theorem empty_proper (ev : H.X.ev w = .own t (t,i) k y)
    (empty : y.fp=[]) (none : ∀ a, y ≠ .acc a) : Proper H w := by
  have no : ¬H.X.Writes w := by
    cases y with
    | acc => exact (none _ rfl).elim
    | _ => simp [Writes,acc?,ev]
  refine ⟨?_,?_,fun h => (no h).elim,?_,fun h => (no h).elim⟩
  · cases y with
    | acc => exact (none _ rfl).elim
    | _ => simp [acc?,ev]
  · cases y with
    | acc => exact (none _ rfl).elim
    | _ => simp [mbUpdate,upd?,acc?,ev]
  intro l h
  simp [In,fp_own ev,empty] at h

set_option maxHeartbeats 500000 in
theorem sound (F : Frame H) (ht : t.1.val=0) (who : H.X.thOf w = some t) :
    Proper H w := by
  obtain ⟨i,k,y,ev,role⟩ := observe F ht who
  cases role with
  | empty h non => exact empty_proper ev h non
  | arg j o n v dec =>
    have decl := parameter H ht dec
    apply Proper.read ev ⟨_,H.param_load decl ev⟩
    intro l hl
    rw [In,fp_own ev] at hl
    obtain ⟨_,hx,rfl⟩ := List.mem_map.mp hl
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    exact .inr (.inl (H.param_space _ (List.mem_of_getElem? decl) (o+q)))
  | input x v which live =>
    have e : H.X.ev w = .own t (t,i) k (.acc ⟨
        (arrayBytes c p.ℓ x (4*tid t) 4).map (some t.1.val,·),.read .weak .ret v⟩) := by
      rw [ht]
      rcases which with rfl|rfl <;> exact ev
    have list : x ∈ [Buffer.cuQ,.cuK] := by rcases which with rfl|rfl <;> simp
    have size : 4*tid t+4 ≤ c.bytes x := by
      rcases which with rfl|rfl <;> change _ ≤ 4*(c.batch+1) <;> omega
    apply Proper.read ev ⟨_,H.prefix_load list live e (fun _ _ => prefix_initial F ht list live e)⟩
    intro l hl
    rw [In,H.array_fp size e] at hl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    exact .inl (by rw [H.graph.space]; rfl)
  | store x v live =>
    have size : 4*tid t+4 ≤ c.bytes x := by
      rcases live with ⟨rfl,h⟩|⟨rfl|rfl,h⟩
      · rw [h]; exact le_rfl
      all_goals change _ ≤ 4*c.batch; omega
    apply Proper.data ev
    intro l hl
    rw [In,fp_own ev] at hl
    have off : x=.counter → tid t=0 := by
      rcases live with ⟨rfl,h⟩|⟨rfl|rfl,h⟩ <;> simp [h]
    obtain ⟨_,_,_,_,rfl⟩ := data_at H size off hl
    exact .inl (by rw [H.graph.space]; rfl)
  | localW =>
    apply Proper.data ev
    exact fun _ h => .inr (by rwa [In,scratch_fp ev] at h)
  | localA => exact Proper.inc F ht ev
  | localR v =>
    obtain ⟨_,⟨P⟩⟩ := openPath H ht
    obtain ⟨rfl,hr,_⟩ := located F ht P ev
    apply Proper.read ev ⟨_,sum_read F ht ev hr⟩
    exact fun _ h => .inr (.inr (by rwa [In,scratch_fp ev] at h))
  | warp m fp =>
    have hit : H.X.In w ((S.prog.env t).meet full m) := by
      rw [In,fp_own ev,fp,History.meet]
      exact .head _
    rw [History.meet,ht] at hit
    refine counted_proper H (counted H (instances H) _ _ _ _) ?_ hit (not_init_own ev)
    simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches,firstIndex]
    rfl
  | bar fp =>
    refine barrier_proper H (barriers H) ht ?_ (not_init_own ev)
    rw [In,fp_own ev,fp,History.bar]
    exact .head _

namespace Proper

theorem nonlocal (h : Proper H w) (hit : H.X.In w l) : H.X.space l ≠ .local := by
  rcases h.area _ hit with sp|sp|hl|sp
  · rw [sp]; simp
  · rw [sp]; simp
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
    intro bad; cases bad
  · rw [sp]; simp

theorem lifetime (h : Proper H w) (ht : t.1.val=0) (who : H.X.thOf w=some t)
    (l : Location) : ¬H.X.Remote w l := by
  rintro ⟨_,hit,place,remote⟩
  rcases h.area _ hit with sp|sp|hl|sp
  · simp [sp] at place
  · simp [sp] at place
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    have zero : t.2.1.val=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (limits H ht).1)
    obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
    apply remote
    cases ev : H.X.ev w with
    | init => simp [thOf,ev] at who
    | own =>
      simp only [originCta,ctaOf,ev,who,H.cta_location,ht,zero,home]
      rfl
    | unit i b =>
      obtain ⟨u,i,r,y,hr,hu,issue⟩ := H.issuer ev
      obtain rfl : u=t := by simpa [thOf,ev,issue] using who
      exact (hu (record H ht hr).1).elim
  · simp [sp] at place

theorem blind (h : Proper H w) (wr : H.X.Writes w) (nr : ¬H.X.Reads w)
    (hit : H.X.In w l) : H.X.space l = .global ∨ l ∈ scratch :=
  ((h.writes wr _ hit).resolve_right (fun v => nr v.1)).2

theorem object (h : Proper H w) (wr : H.X.Writes w) (obj : (H.X.wv w).obj)
    (hit : H.X.In w l) : H.X.space l = .res := by
  rcases h.writes wr _ hit with ⟨⟨n,num⟩,_⟩|⟨_,sp⟩
  · rw [num] at obj
    cases obj
  exact sp

end Proper
end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.sound
#print axioms Lachesis.FA4SplitContext.Prepare.Proper.lifetime
