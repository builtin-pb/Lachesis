import Proofs.FA4Clc.Write.Storage
import Proofs.Kit.Barriers.Continue.Outward
import Proofs.FA4.Addresses
import Proofs.Kit.Matrix.Port

/-!
# The addresses and source operands of the two forms of output

Record enough to identify the writer at each touched byte. An O
transfer can yield zero bytes. A read of shared memory and a global
write are then still present in its result.
-/

namespace Lachesis.FA4Clc.Proof.Out
open Flow Flow.Barriers Flow.Barriers.Walk Mailbox Front Exec.Protocol
open FA4 (mapAt lseAt seqQ)
variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat} {p : Program}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {win : Nat → Nat → Fin 32}
  {v : Fin ℓ.nctas → Stream}
  {index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat}

def base (k u : Nat) := 4096+32768*k+16384*u

def tile (ℓ : KLaunch) (z : Point) (k u : Nat) := FA4.outputCoords (query ℓ z) (head ℓ z) (batch ℓ z) k u

def row (ℓ : KLaunch) (z : Point) (k r : Nat) := 256*query ℓ z + (128*k+r)

def point (v : Fin ℓ.nctas → Stream) (t : Fin ℓ.nctas × Fin ℓ.nthreads) (m : Nat) :=
  (v t.1).tile (ℓ := ℓ) t.1 m

/-- The two typed record shapes, including the PC and the lane that owns each. -/
inductive Sent (ℓ : KLaunch) (d : KDecoded) (t : Fin ℓ.nctas × Fin ℓ.nthreads) (yes : Bool)
    (z : Point) (pc : Nat) (r : StepOut Loc) : Prop
  | scalar (k : Nat) (hk : k < 2) (active : 256 ≤ t.2.val ∧ t.2.val < 384) (site : pc = 6592+10*k)
      (valid : row ℓ z k (t.2.val%128) < seqQ ℓ)
      (record : ∃ ls y, r = ⟨[[.acc ⟨ls,.write .weak y⟩]],[]⟩ ∧
        ∀ l ∈ ls, ∃ j < 4, ℓ.allocLoc 1 (lseAt ℓ (row ℓ z k (t.2.val%128)) (head ℓ z) (batch ℓ z)+j) = some l)
  | tensor (k u : Nat) (hk : k < 2) (hu : u < 2) (active : t.2.val/32 = 13 ∧ yes)
      (site : (pc,k,u) ∈ [(249,0,0),(252,0,1),(257,1,0),(259,1,1)])
      (record : ∃ m ∈ mapAt ℓ d 8, ∃ ps, m.bytes (tile ℓ z k u) (base k u) = some ps ∧
        Tiles.Shipped ℓ d storage t.1 t.2 (base k u) 16384 ps r)

variable {a src dst : Src Nat} {s : State} {cs : List (Src Nat)} {z : Point}
    {ns : List Nat} {zs ts : List Term} {yes : Bool} {label : Option Bool} {x : Nat}

theorem scalar (H : Contract ℓ d) (heap : Tiles.HeapOnly d) (hp : Inside ℓ.grid z)
    (zero : ∀ u ∈ zs, Term.eval (env ℓ z x) u = 0)
    (get : [a].mapM (s.val ((ℓ.prog d).env t)) = some (ts.map (Term.eval (env ℓ z x))))
    (ok : assertion t.2.val yes label s.pc (.st .weak (.sp .global) 4 a [src]) zs ts)
    (data : (s.val ((ℓ.prog d).env t) src).isSome) :
    let op := Instr.st .weak (.sp .global) 4 a [src]
    Can ((ℓ.prog d).env t) s op ∧ ∀ r u, Took ((ℓ.prog d).env t) s op r u →
      Sent ℓ d t yes z s.pc r := by
  simp only [assertion,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,List.contains_iff_mem,decide_eq_true_eq] at ok
  obtain ⟨_,active,k,hk,⟨site,guard⟩,rfl⟩ := ok
  have few : k < 2 := by simp at hk; omega
  obtain ⟨good,val⟩ := (H.rowsAt hp x few (Nat.mod_lt t.2.val (by decide : 0 < 128))).2.2 (zero _ guard)
  have target := (mapM_head.mp get).1
  rw [val] at target
  obtain ⟨_,hh,hb,_⟩ := H.bounds hp
  obtain ⟨align,room,_⟩ := H.lse _ good _ hh _ hb
  obtain ⟨next,steps⟩ := Tiles.scalar (c := t.1) (t := t.2) heap align room target data
  exact ⟨next,fun r u taken => .scalar k few active site good (steps r u taken)⟩

theorem tensor (ha : ℓ.Admits d) (H : Contract ℓ d) (heap : Tiles.HeapOnly d) (hp : Inside ℓ.grid z)
    (mem : Footprints.Holds storage d ℓ) (cert : Certificate d p)
    (maps : ∃ m ∈ mapAt ℓ d 8, FA4.Tile m)
    (get : (dst::src::cs).mapM (s.val ((ℓ.prog d).env t)) = some (ts.map (Term.eval (env ℓ z x))))
    (ok : assertion t.2.val yes label s.pc
      (.cpBulk (.sp .global) (.sp .shared) dst src (.tile [cs]) none none false) zs ts) :
    let op := Instr.cpBulk (.sp .global) (.sp .shared) dst src (.tile [cs]) none none false
    Can ((ℓ.prog d).env t) s op ∧ ∀ r u, Took ((ℓ.prog d).env t) s op r u →
      Sent ℓ d t yes z s.pc r := by
  simp only [assertion,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at ok
  obtain ⟨_,active,⟨j,k,u⟩,site,hj,rfl⟩ := ok
  change s.pc = j at hj
  subst j
  have ⟨hk,hu,fit,align⟩ :
      k < 2 ∧ u < 2 ∧ Tiles.fits storage (base k u) 16384 ∧ base k u % 128 = 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at site
    rcases site with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> decide
  obtain ⟨hd,rest⟩ := mapM_head.mp get
  obtain ⟨hs,args⟩ := mapM_head.mp rest
  have cs_ok := mapM_post args (toInt 32)
  rw [(H.rowsAt hp x hk (by decide : 0 < 128)).1 u hu] at cs_ok
  obtain ⟨m,hm,valid⟩ := maps
  have lookup : ℓ.maps.lookup (paramGeneric+2359296) = some m := by
    obtain ⟨arg,a,eq⟩ := Option.map_eq_some_iff.mp cert.desc
    simpa [mapAt,a,eq] using hm
  obtain ⟨good,space⟩ := Tiles.admitted ha lookup
  have al : m.base % 16 = 0 := by
    by_contra bad
    simp [KLaunch.allocLoc,bad] at space
  have total : (m.bytes (tile ℓ z k u) (base k u)).isSome := by
    simpa [tile,FA4.outputCoords] using valid.bytes_some good al (u : Int)
      (256*query ℓ z+128*k) (head ℓ z) (batch ℓ z) (base k u)
  obtain ⟨ps,box⟩ := Option.isSome_iff_exists.mp total
  have nonneg : ∀ i ∈ tile ℓ z k u, 0 ≤ i := by simp [tile,FA4.outputCoords,add_nonneg]
  obtain ⟨next,steps⟩ := Tiles.store (c := t.1) (t := t.2) heap mem fit space lookup valid.2.2 (valid.unpadded good) nonneg
    (valid.endsWhole good (H.columns m hm) u) box
    (valid.footprint box align)
    (fun a _ hit => (H.output m hm).1 a ⟨_,_,_,_,box,hit,rfl⟩) hs hd cs_ok
  exact ⟨next,fun r s taken => .tensor k u hk hu active site ⟨m,hm,ps,box,steps r s taken⟩⟩

end Lachesis.FA4Clc.Proof.Out
