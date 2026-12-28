import Kernels.FA4SplitContext.PrepareArea

/-! # Prepare never consumes a leftover byte

The parameter and prefix arrays come from the host. The scalar word
in shared memory is produced by the lane-zero reset and increment.
Meeting and barrier reads consume their own synchronization objects. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {w r : H.E}
  {l : Location} {i k : Nat} {v : Val}

private theorem localA (F : Frame H) (ht : t.1.val = 0)
    (ev : H.X.ev r = .own t (t,i) k (.acc ⟨scratch,increment c.work v⟩))
    (rf : H.X.rf w l r) : H.X.wv w ≠ .leftover := by
  obtain ⟨_,⟨P⟩⟩ := openPath H ht
  obtain rfl := (located F ht P ev).1
  obtain ⟨d,j,hd,ne,cause,only⟩ := prior F ht ev
  obtain ⟨wr,_,hw,hr⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,scratch_fp ev] at hr
  have zero : H.X.Writes d := by rw [Writes,acc?,hd]; rfl
  have atD : H.X.In d l := by rwa [In,scratch_fp hd]
  have ni : ¬H.X.IsInit w := fun init =>
    H.ok.no_read_init rf init zero atD (not_init_own hd) ne cause
  rcases only w l hr wr ni hw with rfl|rfl
  · rw [wv,acc?,hd]; intro bad; cases bad
  rw [increment_value F ht ev]
  simp

private theorem localR (F : Frame H) (ht : t.1.val = 0)
    (ev : H.X.ev r = .own t (t,i) k (.acc ⟨scratch,.read .weak .ret v⟩))
    (rf : H.X.rf w l r) : H.X.wv w ≠ .leftover := by
  obtain ⟨_,⟨P⟩⟩ := openPath H ht
  obtain ⟨rfl,read,_⟩ := located F ht P ev
  obtain ⟨u,hu,lead⟩ := zero_in H ht
  obtain ⟨a,j,y,ha,cause⟩ := posted F ht hu lead ev read
  obtain ⟨d,q,hd,_,_,only⟩ := prior F hu ha
  obtain ⟨wr,_,hw,hr⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,scratch_fp ev] at hr
  have add : H.X.Writes a := by rw [Writes,acc?,ha]; rfl
  have atA : H.X.In a l := by rwa [In,scratch_fp ha]
  have diff : a ≠ r := by
    rintro rfl
    have bad := ha.symm.trans ev
    simp [increment] at bad
  have ni : ¬H.X.IsInit w := fun init =>
    H.ok.no_read_init rf init add atA (not_init_own ha) diff cause
  rcases only w l hr wr ni hw with rfl|rfl
  · rw [wv,acc?,hd]; intro bad; cases bad
  rw [increment_value F hu ha]
  simp

theorem initialized (F : Frame H) (ht : t.1.val = 0) (who : H.X.thOf r = some t)
    (rf : H.X.rf w l r) (plain : H.X.obj r = false) : H.X.wv w ≠ .leftover := by
  obtain ⟨i,k,y,ev,role⟩ := observe F ht who
  obtain ⟨wr,rd,hw,hr⟩ := H.ok.wf.rf_wf _ _ _ rf
  cases role with
  | empty fp _ => simp [In,fp_own ev,fp] at hr
  | arg j o n v dec =>
    have decl := parameter H ht dec
    rw [In,fp_own ev] at hr
    obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hr
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
    have sp := H.param_space _ (List.mem_of_getElem? decl) (o+q)
    obtain ⟨z,y,hwv⟩ := H.param_only sp wr hw
    rw [In,Exec.fp,hwv,List.mem_singleton] at hw
    subst z
    rw [wv,hwv,H.graph.initial_value hwv]
    change S.prog.init (some t.1.val,.byte (argVar scheduler.program j).name none (o+q)) ≠ .leftover
    rw [H.param_init _ decl]
    simp
  | input x v which live =>
    have e : H.X.ev r = .own t (t,i) k (.acc ⟨
        (arrayBytes c p.ℓ x (4*tid t) 4).map (some t.1.val,·),.read .weak .ret v⟩) := by
      rw [ht]
      rcases which with rfl|rfl <;> exact ev
    have list : x ∈ [Buffer.cuQ,.cuK] := by rcases which with rfl|rfl <;> simp
    have size : 4*tid t+4 ≤ c.bytes x := by
      rcases which with rfl|rfl <;> change _ ≤ 4*(c.batch+1) <;> omega
    obtain ⟨z,y,hwv⟩ := prefix_initial F ht list live e rf
    rw [In,Exec.fp,hwv,List.mem_singleton] at hw
    rw [In,H.array_fp size e] at hr
    obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    subst z
    have first : x ∈ [Buffer.cuQ,.cuK,.q,.k] := by rcases which with rfl|rfl <;> simp
    rw [wv,hwv,H.graph.initial_value hwv,H.input_byte first size (List.mem_range.mp hj)]
    simp
  | store | localW => simp [Reads,acc?,ev,Op.reads] at rd
  | localA => exact localA F ht ev rf
  | localR => exact localR F ht ev rf
  | warp m fp =>
    have hw : H.X.In r (some (firstIndex H).val,.meet t.2.1.val (tid t/32) full m) := by
      rw [In,fp_own ev,fp,History.meet,ht]
      exact .head _
    have obj := ((counted H (instances H) _ _ _ _).reads (.inl rd) (not_init_own ev) hw).2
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

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.initialized
