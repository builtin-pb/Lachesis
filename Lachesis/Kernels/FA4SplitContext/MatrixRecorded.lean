import Kernels.FA4SplitContext.MatrixGatePlan

/-! # Accounting for every participant at either launch barrier -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Gate
open Front Flow
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j k n x m : Nat}
  {y : Ev Location}

open Exec
variable {e : H.E}

theorem isolate (F : Frame H) (ht : t.1.val = 1) (ev : H.X.ev e = .own t (t,i) k y)
    (hr : (H.runs t)[i]? = some r) :
    FreeAt 2 r ∨ ∃ m, At H t.2.1.val t m i ∧ ∃ s u w, r = mark (S.prog.env t) s u w := by
  by_cases q : Seed.Quiet r
  · exact .inl (clean q)
  obtain ⟨s,z,h,next⟩ := standing F ht ev hr q
  rcases step H ht h.body h.regs next with free|⟨w,u,site,rfl⟩
  · exact .inl free
  obtain ⟨group,_,half,kind⟩ := selected h.ok site
  exact .inr ⟨_,⟨ht,group,rfl,half,⟨s,u,w,hr,rfl,kind⟩,h.past⟩,s,u,w,rfl⟩

theorem located (F : Frame H) (ht : t.1.val = 1) (ev : H.X.ev e = .own t (t,i) k y)
    (hit : Hit H t i m) : At H t.2.1.val t m i := by
  obtain ⟨s,u,b,hr,_,_⟩ := id hit
  rcases isolate F ht ev hr with free|⟨n,h,_⟩
  · exact (hit.used hr ht free).elim
  have eq := (hit.pc hr).symm.trans (h.hit.pc hr)
  rwa [eq]

theorem At.prior {w : H.E} {v : Val} (h : At H x t (m+1) i)
    (F : Frame H) (ev : H.X.ev w = .own t (t,i) 2 (inc x v)) :
    m = 0 ∧ ∃ j < i, At H x t m j := by
  obtain rfl : m = 0 := by have := h.half; omega
  obtain ⟨j,lt,hit⟩ := h.past.early rfl
  obtain ⟨s,u,b,hr,_,_⟩ := id hit
  have visible := H.visible_before ev lt hr
  obtain ⟨e,he⟩ := visible (k:=0) (j:=0) rfl
  exact ⟨rfl,j,lt,h.cta ▸ located F h.launch he hit⟩

private theorem no_unit (F : Frame H) {w y}
    (he : H.X.ev e = .unit w y) (hl : H.X.In e (loc x)) : False := by
  have lone : (Lachesis.ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
    (some 1,.bar x 2) := inferInstance
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨u,i,d,j,r,y,_,hr,hy,hi,hb⟩ := Prog.unit_name hn he
  simp only [Access.mk.injEq] at hb
  rw [In,fp_unit he,hb.1] at hl
  have raw := lone.mem.mp hl
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
  have mem := List.mem_of_getElem? hj
  have at_ := List.mem_of_getElem? hs
  have ht : u.1.val = 1 := by
    obtain ⟨q,rfl⟩ := H.raw_record hr
    obtain ⟨y,_,rfl⟩ := Launches.mem_unit
      (List.mem_flatten.mpr ⟨st,at_,mem⟩ : y ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
    obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
    exact Option.some.inj (Prod.mk.inj eq).1
  obtain ⟨w,n,_,z,_,_,issue⟩ := H.issuer he
  obtain ⟨n',m,eq,em,_⟩ := Prog.own_name hn issue
  have idx := (Prod.mk.inj eq).2
  subst n'
  cases em.symm.trans hi
  rcases isolate F ht issue hr with clear | ⟨_,_,_,_,_,rfl⟩
  · exact clear.2 st at_ _ mem _ _ raw
  contradiction

private theorem touching (F : Frame H)
    (hi : ¬H.X.IsInit e) (hl : H.X.In e (loc x)) :
    (phases H).Arr x e ∨ (phases H).Wait x e := by
  cases he : H.X.ev e with
  | init => exact (hi ⟨_,_,he⟩).elim
  | unit => exact (no_unit F he hl).elim
  | own t q k y =>
    obtain ⟨i,j,rfl,hx⟩ := H.own he
    obtain ⟨r,hr,hk⟩ := Option.bind_eq_some_iff.mp hx
    rw [In,fp_own he] at hl
    have lone : (Lachesis.ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
        (some 1,.bar x 2) := inferInstance
    have inRaw : (some 1,.bar x 2) ∈ y.fp := lone.mem.mp hl
    have ht : t.1.val = 1 := (Option.some.inj (H.raw_owner hx inRaw)).symm
    rcases isolate F ht he hr with away|⟨m,atM,s,u,b,rfl⟩
    · obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hk
      exact (away.1 st (List.mem_of_getElem? hs) y (List.mem_of_getElem? hj) _ _ inRaw).elim
    cases b <;> rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
      simp [mark,syncEvs,meetEv,barEvs] at hk
    all_goals subst y
    all_goals try (simp [Ev.fp,History.bar,History.meet] at inRaw; done)
    all_goals
      have eq : (S.prog.env t).bar 2 = loc x := (List.mem_singleton.mp inRaw).symm
      have cta : t.2.1.val = x := by simpa [History.bar,loc,ht] using eq
      subst x
      rw [eq] at he
    all_goals try exact .inl ⟨m,_,t,i,_,atM,rfl,he⟩
    have prev : ownAt H.runs t i 2 0 = some (inc t.2.1.val (u.own 2)) := by
      rw [ownAt,hr,mark,eq]
      rfl
    obtain ⟨w,hw⟩ := H.earlier he (.inr ⟨rfl,by decide⟩) prev
    exact .inr ⟨m+1,t,m,i,w,_,_,atM,rfl,hw,he⟩

theorem recordings (F : Frame H) : Recordings H where
  touches := touching F

end Lachesis.FA4SplitContext.Tile.Matrix.Gate
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Gate.recordings
