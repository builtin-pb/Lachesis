import Kernels.FA4SplitContext.CombineObserved
import Kernels.FA4SplitContext.CombinePartial

/-! # Reading the counts and only active split slots -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j b n off k h s : Nat}
  {y : Ev Location} {r w : H.E} {l : Location} {x : Buffer}

theorem parameter (H : History c S p f a) (ht : t.1.val = 2)
    (decl : combine.program.params[i]? = some (argVar combine.program i)) :
    S.launches[t.1].d.params[i]? = some (argVar combine.program i) := by
  rw [H.third ht,CScan.kernel H,decl]

theorem shared_space (H : History c S p f a) (ht : t.1.val = 2)
    (hit : l ∈ localBytes t off n) : H.X.space l = .shared := by
  obtain ⟨_,_,rfl⟩ := (Shared.member ht).mp hit
  simp only [H.graph.space,Shared.addr,Launches.prog,Option.bind_some,H.launches]
  rfl

theorem Touch.heap (h : Touch t c p y) (ht : t.1.val = 2)
    (ev : H.X.ev r = .own t (t,i) k y)
    (hit : H.X.In r l) (sp : H.X.space l = .global) :
    ∃ x j v, (x = .cuQ ∧ j ≤ c.batch ∨ x = .counts ∧ j < c.batch) ∧
      H.X.ev r = .own t (t,i) k
        (.acc ⟨source c p.ℓ x (4*j) 4,.read .weak .ret (.num v)⟩) := by
  cases h with
  | input x j v live => exact ⟨_,_,_,live,ev⟩
  | empty fp _ _ => simp [In,fp_own ev,fp] at hit
  | arg j o n v decl =>
    rw [In,fp_own ev] at hit
    obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hit
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
    have hs := H.param_space _ (List.mem_of_getElem? (parameter H ht decl)) (o+q)
    cases hs.symm.trans sp
  | localW | localR =>
    rw [In,Shared.fp ev] at hit
    cases (shared_space H ht hit).symm.trans sp
  | warp _ fp | bar fp =>
    rw [In,fp_own ev,fp] at hit
    simp [History.meet,History.bar] at hit
    subst l
    simp only [H.graph.space,Launches.prog,Option.bind_some,ht,H.launches] at sp
    cases sp

set_option maxRecDepth 8192 in
theorem input_size (live : x = .cuQ ∧ j ≤ c.batch ∨ x = .counts ∧ j < c.batch) :
    4*j+4 ≤ c.bytes x := by
  rcases live with ⟨rfl,le⟩|⟨rfl,lt⟩
  · change _ ≤ 4*(c.batch+1); omega
  change _ ≤ 4*c.batch; omega

theorem global_of (H : History c S p f a) (at_ : AtByte f.ℓ (c.base x+j) l) :
    H.X.space l = .global := by
  obtain ⟨_,_,rfl⟩ := at_
  rw [H.graph.space]; rfl

variable (F : Frame H) (G : Supply H) (U : H.Units) (ht : t.1.val = 2)
  (pres : H.Present t) (who : H.X.thOf r = some t)
include F G U ht pres who

theorem reads (rd : H.X.Reads r) (hit : H.X.In r l) (hj : j < c.bytes x)
    (at_ : AtByte f.ℓ (c.base x+j) l) : x ∈ [Buffer.cuQ,.counts,.part,.logs] := by
  cases observe F G U ht pres who with
  | own ev h =>
    obtain ⟨y,s,v,live,e⟩ := h.heap ht ev hit (global_of H at_)
    obtain ⟨_,lim,loc⟩ := CScan.word_byte H ht (input_size live) e hit
    obtain rfl := (at_.same H.contract hj lim loc).1
    rcases live with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  | output _ _ ev => simp [Exec.Reads,acc?,ev,Op.reads] at rd
  | transfer _ live D which =>
    rcases which with rfl|rfl
    · obtain ⟨y,hy,_,lim,loc⟩ := D.heap G ht live hit
      obtain rfl := (at_.same H.contract hj lim loc).1
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)
    simp [Exec.Reads,acc?,D.write,Op.reads] at rd

theorem handoff (hit : H.X.In r l) (hx : x ∈ [Buffer.part,.logs])
    (hj : j < c.bytes x) (at_ : AtByte f.ℓ (c.base x+j) l) :
    ((H.X.ctaOf r).1 = 2 ∧ ∃ z, H.X.rf z l r ∧ ¬H.X.IsInit z ∧ (H.X.ctaOf z).1 = 1) ∧
    ∀ b < c.batch, ∀ i < c.nq b, ∀ h < 16, ∀ s < c.splits, c.count b ≤ s →
      (∀ j < 512, ¬AtByte f.ℓ (c.base .part + 4*c.vector (c.q b+i) h 0 s + j) l) ∧
      (∀ j < 4, ¬AtByte f.ℓ (c.base .logs + 4*c.logIndex (c.q b+i) h s + j) l) := by
  have sp := global_of H at_
  cases observe F G U ht pres who with
  | own ev h =>
    obtain ⟨y,s,v,live,e⟩ := h.heap ht ev hit sp
    obtain ⟨_,lim,loc⟩ := CScan.word_byte H ht (input_size live) e hit
    obtain rfl := (at_.same H.contract hj lim loc).1
    rcases live with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp at hx
  | output A T ev =>
    have wr : H.X.Writes r := by rw [Writes,acc?,ev]; rfl
    obtain ⟨_,_,_,dest,_,lim,loc⟩ := H.combine_confined ht who wr hit sp
    obtain rfl := (at_.same H.contract hj lim loc).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simp at dest
  | transfer _ live D which =>
    rcases which with rfl|rfl
    · exact D.used G ht live hit
    rw [In,D.footprint rfl] at hit
    cases (shared_space H ht hit).symm.trans sp

theorem unused (hit : H.X.In r l) (hb : b < c.batch) (hi : i < c.nq b)
    (hh : h < 16) (hs : s < c.splits) (skip : c.count b ≤ s) :
    (∀ j < 512, ¬AtByte f.ℓ (c.base .part + 4*c.vector (c.q b+i) h 0 s + j) l) ∧
    (∀ j < 4, ¬AtByte f.ℓ (c.base .logs + 4*c.logIndex (c.q b+i) h s + j) l) := by
  have hr := H.contract.query_lt hb hi
  constructor
  · intro j hj loc
    have up := Call.vector_bound hr hh (e:=127) (by decide) hs
    have bound : 4*c.vector (c.q b+i) h 0 s+j < c.bytes .part := by
      unfold Call.vector at up ⊢; omega
    have h := handoff F G U ht pres who hit (by simp) bound (by rwa [←Nat.add_assoc])
    exact (h.2 b hb i hi _ hh s hs skip).1 j hj loc
  intro j hj loc
  have up := Call.logIndex_bound hr hh hs
  have bound : 4*c.logIndex (c.q b+i) h s+j < c.bytes .logs := by omega
  have h := handoff F G U ht pres who hit (by simp) bound (by rwa [←Nat.add_assoc])
  exact (h.2 b hb i hi _ hh s hs skip).2 j hj loc

end Lachesis.FA4SplitContext.Combine
