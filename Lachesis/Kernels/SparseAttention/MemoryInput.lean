import Kernels.SparseAttention.MemoryDrop
import Kernels.SparseAttention.MemorySpanUse

/-! # Owners in an input stage

The flat tile number orders stage occupation globally. Within
the opening tile of a row, Q precedes the first cache fill. Its
main strip temporarily uses the stage of the second tile.
-/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress

structure Place (H : History k d) (c z : Nat) (e : H.E) (t : Thread k)
    (r p I : Nat) : Prop where
  cta : t.1.val = c
  visit : Visit k t.1 0 0 (tasks k H.runs t.1) r p I
  hit : H.X.In e (sm c z)

structure Query (H : History k d) (c z : Nat) (e : H.E) (t : Thread k)
    (n r p I : Nat) (rot : Bool) (i : Nat) : Prop extends Place H c z e t r p I where
  issuer : Issuer t
  strip : i < (Box.Head.q rot).strips
  region : (z < 196608 ∧ rot = false ∧ z/65536 = (I+1)%3 ∧ i = z/8192%8) ∨
    (196608 ≤ z ∧ rot = true ∧ i = z/4096%2)
  stamp : H.AtTick t n (.arrive (Box.qbar rot) p (1+i))
  body : Fill H c z e t n .bulkMb

structure Gather (H : History k d) (c z : Nat) (e : H.E) (t : Thread k)
    (n r p I j g i : Nat) : Prop extends Place H c z e t r p I where
  warp : Gatherer t
  tile : j < tiles k r
  active : skipped k r j (wp t-4) = false
  group : g < 4
  strip : i < 8
  region : z < 196608 ∧ z/65536 = (I+j)%3 ∧ i = z/8192%8 ∧ g = z/2048%4 ∧ wp t-4 = z/512%4
  stamp : H.AtTick t n (.arrive (Box.target ((I+j)%3) i) ((I+j)/3) (Box.seat (wp t-4) g i))
  body : Fill H c z e t n .bulkMb

structure Rope (H : History k d) (c z : Nat) (e : H.E) (t : Thread k)
    (n r p I j g : Nat) : Prop extends Place H c z e t r p I where
  warp : 10 ≤ wp t
  tile : j < tiles k r
  lane : t.2.val-320 < 64
  part : g < 8
  region : 196608 ≤ z ∧ sm c z ∈ smBytesAt t.1 (Rotary.offset (t.2.val-320) g) 16
  prior : Prior H t n (rotaryBlock p I j g)
  issue : ∃ R, (H.runs t)[n]? = some R ∧ Cursor.isIssue R = true
  body : Fill H c z e t n .cpAsync

inductive Kind (k : KLaunch) (r p I z : Nat) : Nat → Nat → Cursor → AsyncOp → Prop
  | copy {i} (hi : i < 18)
      (region : (z < 196608 ∧ 2 ≤ i ∧ z/65536 = (I+1)%3) ∨ (196608 ≤ z ∧ i < 2)) :
      Kind k r p I z (8*I+1) (queryTime I i) (queryPos p i) (.tcCp true)
  | key {j i} (hj : j < tiles k r) (hi : i < 18)
      (region : (z < 196608 ∧ 2 ≤ i ∧ z/65536 = (I+j)%3 ∧ z/32768%2 = (i-2)/8) ∨
        (196608 ≤ z ∧ i < 2)) :
      Kind k r p I z (8*(I+j)+3) (scoreTime (I+j) i) (scorePos (I+j) i) (.mma 400 (64,128) true)
  | value {j u i} (hj : j < tiles k r) (hu : u < 2) (hi : i < 4)
      (region : z < 196608 ∧ z/65536 = (I+j)%3) :
      Kind k r p I z (8*(I+j)+3) (Job.pv k ⟨r,p,I⟩ j)
        (block 229552 (I+j+1) (2*i+u)) (.mma (128*u) (64,256) true)

structure Sample (H : History k d) (c z : Nat) (e : H.E) (t : Thread k)
    (n r p I b m : Nat) (s : Cursor) (op : AsyncOp) : Prop extends Place H c z e t r p I where
  issuer : Issuer t
  site : Kind k r p I z b m s op
  prior : Prior H t n s
  enter : Entered H t n s
  event : ∃ x ls v, H.X.ev x = .own t (t,n) 0 (.issue op) ∧
    H.X.ev e = .unit x ⟨ls,.read .weak (.feed .src) v⟩ ∧ LocalBytes c ls

inductive Use (H : History k d) (c z : Nat) : H.E → Nat → Prop
  | query {e t n r p I rot i} (q : Query H c z e t n r p I rot i) : Use H c z e (8*I)
  | gather {e t n r p I j g i} (a : Gather H c z e t n r p I j g i) : Use H c z e (8*(I+j)+2)
  | rope {e t n r p I j g} (a : Rope H c z e t n r p I j g) : Use H c z e (8*(I+j)+2)
  | sample {e t n r p I b m s op} (a : Sample H c z e t n r p I b m s op) : Use H c z e b
  | output {e B wr} (out : Outgoing H c z e B wr) : Use H c z e (8*B+4+(!wr).toNat)

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {r p I c z n : Nat} {e : H.E}
variable {b m : Nat} {S : Cursor} {op : AsyncOp}

theorem Sample.noWrite (a : Sample H c z e t n r p I b m S op) : ¬H.X.Writes e := by
  obtain ⟨_,_,_,_,he,_⟩ := a.event
  simp [Exec.Writes,Exec.acc?,he,Op.writes]

theorem Sample.stamp (a : Sample H c z e t n r p I b m S op) : Stamp H t S m := by
  cases a.site with
  | copy => exact .query a.issuer a.visit
  | key hj hi => exact .score a.issuer a.visit hj hi
  | value hj => exact .product a.issuer a.visit hj

theorem Use.payload (h : Use H c z e b) : Payload H c e := by
  cases h with
  | query a | gather a | rope a => exact a.body.payload
  | sample a =>
    obtain ⟨_,_,_,hx,he,_⟩ := a.event
    exact .read a.cta hx he
  | output a => exact a.payload

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Use.payload
