import Kernels.FA4SplitContext.StreamSources

/-! # Host arguments, scalar reset and combine staging -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w r d e : H.E} {l : Location} {x j : Nat}
variable (V : Verification H)
include V

private theorem shared_num (ht : t.1.val=0 ∨ t.1.val=2) (who : H.X.thOf r=some t)
    (hit : H.X.In r l) (sp : H.X.space l=.shared)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hw : H.X.In w l) : ∃ n,H.X.wv w=.num n := by
  obtain ⟨u,other,_⟩ := H.by_thread ni
  have eq : u.1.val=t.1.val := by
    by_contra ne
    cases sp.symm.trans (H.overlap_global ne other who hw hit)
  rcases ht with ht|ht
  · rcases (Prepare.sound V.F (eq.trans ht) other).writes wr _ hw with ⟨num,_⟩|⟨_,bad⟩
    · exact num
    cases sp.symm.trans bad
  rcases (Combine.sound V.F V.supply V.U (eq.trans ht) (V.all u) other).writes wr _ hw with
    ⟨num,_⟩|⟨_,bad⟩
  · exact num
  cases sp.symm.trans bad

omit V in
private theorem arg_num {v : Var} {i : Nat} {k o n val s q}
    (decl : S.launches[t.1].d.params[i]?=some v)
    (ev : H.X.ev r=.own t q k (.acc ⟨paramBytes (S:=S) t.1 v o n,.read s .ret val⟩))
    (hit : H.X.In r l) (wr : H.X.Writes w) (hw : H.X.In w l) : ∃ a,H.X.wv w=.num a := by
  rw [In,fp_own ev] at hit
  obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hit
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hl
  have sp := H.param_space _ (List.mem_of_getElem? decl) (o+z)
  rw [initial_value (H.param_only sp wr hw) hw]
  exact ⟨_,H.param_init _ decl (o+z)⟩

open Prepare in
private theorem scratch_feed {i k v}
    (ht : t.1.val=0) (who : H.X.thOf r=some t) (hit : H.X.In r l)
    (wr : H.X.Writes w) (hw : H.X.In w l)
    (ev : H.X.ev r=.own t (t,i) k (.acc ⟨scratch,increment c.work v⟩) ∨
      H.X.ev r=.own t (t,i) k (.acc ⟨scratch,.read .weak .ret v⟩)) :
    (∃ n,H.X.wv w=.num n) ∨ H.X.Cause r w ∨
      ∃ d,H.X.Writes d ∧ H.X.In d l ∧ H.X.co w d ∧ d≠r ∧ H.X.Cause d r := by
  have mem : l ∈ scratch := by rcases ev with ev|ev <;> rwa [In,scratch_fp ev] at hit
  by_cases ini : H.X.IsInit w
  swap
  · apply Or.inl
    apply V.shared_num (.inl ht) who hit _ wr ini hw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
    rfl
  obtain ⟨_,⟨P⟩⟩ := openPath H ht
  right;right
  rcases ev with ev|ev
  · obtain rfl := (located V.F ht P ev).1
    obtain ⟨d,j,hd,ne,cause,_⟩ := prior V.F ht ev
    exact previous ini hw (by rw [Writes,acc?,hd]; rfl) (not_init_own hd)
      (by rwa [In,scratch_fp hd]) ne cause
  obtain ⟨rfl,read,_⟩ := located V.F ht P ev
  obtain ⟨u,hu,lead⟩ := zero_in H ht
  obtain ⟨d,_,_,ha,cause⟩ := posted V.F ht hu lead ev read
  have diff : d≠r := by
    rintro rfl
    have bad := ha.symm.trans ev
    simp [increment] at bad
  exact previous ini hw (by rw [Writes,acc?,ha];rfl) (not_init_own ha)
    (by rwa [In,scratch_fp ha]) diff cause

open Prepare in
theorem first_feed (ht : t.1.val=0) (who : H.X.thOf r=some t)
    (rd : H.X.Reads r) (plain : H.X.obj r=false) (hr : H.X.In r l)
    (wr : H.X.Writes w) (hw : H.X.In w l) (tag : l.1 ≠ none) :
    (∃ n,H.X.wv w=.num n) ∨ H.X.Cause r w ∨
      ∃ d,H.X.Writes d ∧ H.X.In d l ∧ H.X.co w d ∧ d≠r ∧ H.X.Cause d r := by
  obtain ⟨i,k,y,ev,role⟩ := observe V.F ht who
  cases role with
  | empty fp _ => simp [In,fp_own ev,fp] at hr
  | arg j o n v dec => exact .inl (arg_num (parameter H ht dec) ev hr wr hw)
  | input x v which live =>
    have e : H.X.ev r = .own t (t,i) k (.acc ⟨
        (arrayBytes c p.ℓ x (4*tid t) 4).map (some t.1.val,·),.read .weak .ret v⟩) := by
      rw [ht]
      rcases which with rfl|rfl <;> exact ev
    have list : x ∈ [Buffer.cuQ,.cuK] := by rcases which with rfl|rfl <;> simp
    have size : 4*tid t+4 ≤ c.bytes x := by
      rcases which with rfl|rfl <;> change _ ≤ 4*(c.batch+1) <;> omega
    rw [In,H.array_fp size e] at hr
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
    exact (tag rfl).elim
  | store | localW => simp [Reads,acc?,ev,Op.reads] at rd
  | localA => exact V.scratch_feed ht who hr wr hw (.inl ev)
  | localR => exact V.scratch_feed ht who hr wr hw (.inr ev)
  | warp m fp =>
    have hw : H.X.In r (some (firstIndex H).val,.meet t.2.1.val (tid t/32) Lachesis.full m) := by
      rw [In,fp_own ev,fp,History.meet,ht]
      exact .head _
    have obj := ((Prepare.counted H (instances H) _ _ _ _).reads (.inl rd) (not_init_own ev) hw).2
    cases plain.symm.trans obj
  | bar fp =>
    have hb : H.X.In r ((S.prog.env t).bar 0) := by
      rw [In,fp_own ev,fp,History.bar]
      exact .head _
    obtain ⟨_,_,_,_,⟨_,he⟩|⟨_,_,he⟩⟩ :=
      H.bar_events t (barriers H) ht hb (not_init_own ev)
    all_goals
      rw [obj,acc?,he] at plain
      exact ((by decide : true ≠ false) plain).elim

open Combine in
theorem last_feed (ht : t.1.val=2) (who : H.X.thOf r=some t)
    (rd : H.X.Reads r) (plain : H.X.obj r=false) (hr : H.X.In r l)
    (wr : H.X.Writes w) (hw : H.X.In w l) (tag : l.1 ≠ none) :
    (∃ n,H.X.wv w=.num n) ∨ H.X.Cause r w ∨
      ∃ d,H.X.Writes d ∧ H.X.In d l ∧ H.X.co w d ∧ d≠r ∧ H.X.Cause d r := by
  cases observe V.F V.supply V.U ht (V.all t) who with
  | output _ _ ev => simp [Exec.Reads,acc?,ev,Op.reads] at rd
  | transfer _ live D which =>
    rcases which with rfl|rfl
    · obtain ⟨_,_,_,_,_,_,rfl⟩ := D.heap V.supply ht live hr
      exact (tag rfl).elim
    simp [Exec.Reads,acc?,D.write,Op.reads] at rd
  | own ev role =>
    cases role with
    | empty fp _ _ => simp [In,fp_own ev,fp] at hr
    | arg j o n v dec => exact .inl (arg_num (parameter H ht dec) ev hr wr hw)
    | input _ _ _ live =>
      obtain ⟨_,_,_,_,rfl⟩ := CScan.word_byte H ht (input_size live) ev hr
      exact (tag rfl).elim
    | localW => simp [Exec.Reads,acc?,ev,Op.reads] at rd
    | localR =>
      have ok := Shared.safe V.F V.supply V.U ht (V.all t) ev hr
      obtain ⟨⟨x,n,rfl⟩,_⟩ := here ht who (Shared.fp ev) hr
      by_cases ini : H.X.IsInit w
      swap
      · exact .inl (V.shared_num (.inr ht) who hr (here ht who (Shared.fp ev) hr).space wr ini hw)
      obtain ⟨d,rf⟩ := H.ok.wf.rf_total _ _ rd hr
      obtain ⟨wd,_,hd,_⟩ := H.ok.wf.rf_wf _ _ _ rf
      have ni : ¬H.X.IsInit d := by
        intro init
        apply ok.known rf
        rw [initial_value init hd]
        simp only [Shared.addr,Launches.prog,Option.bind_some,H.launches]
        rfl
      have ne : d≠r := by rintro rfl; exact H.ok.rf_self rf rd.not_init
      exact .inr (.inr (previous ini hw wd ni hd ne
        ((ok.order wd ni hd hr).resolve_right (H.ok.not_cause_rf rf))))
    | warp m fp =>
      have hw : H.X.In r (some (thirdIndex H).val,.meet t.2.1.val (t.2.2.val/32) Lachesis.full m) := by
        rw [In,fp_own ev,fp,History.meet,ht]
        exact .head _
      have obj := ((Prepare.counted H (instances H) _ _ _ _).reads (.inl rd) (not_init_own ev) hw).2
      cases plain.symm.trans obj
    | bar fp =>
      have hb : H.X.In r ((S.prog.env t).bar 0) := by
        rw [In,fp_own ev,fp,History.bar]
        exact .head _
      obtain ⟨_,_,_,_,⟨_,he⟩|⟨_,_,he⟩⟩ :=
        H.bar_events t (barriers H) ht hb (not_init_own ev)
      all_goals
        rw [obj,acc?,he] at plain
        exact ((by decide : true ≠ false) plain).elim

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.first_feed
#print axioms Lachesis.FA4SplitContext.Verification.last_feed
