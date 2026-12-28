import Kernels.TopK.P3
import Kernels.TopK.H7

/-! # RESCAN1's counts for a probed bin -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable {t : Thread k}
/-- RESCAN1's turn in a round for a probed bin: a score of the bin with the pivot's high digits is counted by its next. -/
def rcE (z b0 bz u29 mk sh p : Nat) (_ u : Nat) (K : Tree) : Tree := kS ((AluOp.shl 32).apply [u, 16]) fun B => br ((AluOp.setp Cmp.ne 32 false).apply [B, b0]) (br ((AluOp.and 1).apply [u29, (AluOp.setp Cmp.ne 32 false).apply [(AluOp.and 32).apply [(AluOp.sub 32).apply [k16 u, bz], mk], p]])
  (.act (.atom (.alu (.add 32)) (dis 32 ((AluOp.add 32).apply [z, (AluOp.and 32).apply [(AluOp.shl 32).apply [(AluOp.shr 32 false).apply [(AluOp.sub 32).apply [k16 u, bz], sh], 2], 8188]]) 528) 1) fun _ => K) K) K
/-- What RESCAN1's trees go back to, which takes the arguments of a round. -/
abbrev Fn25 : Type := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Tree
variable {c : RsP}
/-- A round begins. -/
def nz1 (i : Nat) : Nat := AluOp.apply (.setp .ne 32 false) [i, 0]
def cl1 (pb i : Nat) : Nat := AluOp.apply (.not 1) [AluOp.apply (.or 1) [pb, nz1 i]]
omit [Behind] in
set_option maxRecDepth 100000 in
theorem T13582_eq {F m : Nat} {rc : Fn25} {i p rm c1 c2 sh mk g y0 q : Nat} (h2 : v2 k t = q) (hq : q < 1024) (hn : ((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]) < 2 ^ 32) (hy : y0 + 82560 < 2 ^ 32) (hp : ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) = y0) : rsA t c i p rm c1 c2 (T13582 (t := t) F rc (m + 1)) (nz1 i) sh mk g c.nl =
    .tau (vT (rcE (win k t + 1280) c.b0 c.bz (nz1 i) mk sh p) (fun j => y0 + 17024 + 2048 * j) q (min ((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]) 16384) (rsA t c i p rm c1 c2 (T14117 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g c.nl) 16 0) := by
  refine congrArg Tree.tau ?_
  let Er (a : List Nat) (K : Tree) : Tree := rcE (win k t + 1280) c.b0 c.bz (nz1 i) mk sh p 0 (a.getD 0 0) K
  let Y := rsA t c i p rm c1 c2 (T14117 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g c.nl
  refine vstep (n := 15) (j := 0) (tst := (AluOp.setp Cmp.le 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), v2 k t]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 17024) (Er := Er) (X := rsA t c i p rm c1 c2 (T13623 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tst0 h2 hn hq) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 14) (j := 1) (tst := (AluOp.setp Cmp.ge 32 false).apply [v1104 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 19072) (Er := Er) (X := rsA t c i p rm c1 c2 (T13656 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 1024) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 13) (j := 2) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9022 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 21120) (Er := Er) (X := rsA t c i p rm c1 c2 (T13689 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 2048) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 12) (j := 3) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9023 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 23168) (Er := Er) (X := rsA t c i p rm c1 c2 (T13722 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 3072) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 11) (j := 4) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9024 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 25216) (Er := Er) (X := rsA t c i p rm c1 c2 (T13755 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 4096) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 10) (j := 5) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9025 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 27264) (Er := Er) (X := rsA t c i p rm c1 c2 (T13788 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 5120) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 9) (j := 6) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9026 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 29312) (Er := Er) (X := rsA t c i p rm c1 c2 (T13821 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 6144) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 8) (j := 7) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9027 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 31360) (Er := Er) (X := rsA t c i p rm c1 c2 (T13854 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 7168) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 7) (j := 8) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9028 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 33408) (Er := Er) (X := rsA t c i p rm c1 c2 (T13887 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 8192) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 6) (j := 9) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9029 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 35456) (Er := Er) (X := rsA t c i p rm c1 c2 (T13920 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 9216) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 5) (j := 10) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9030 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 37504) (Er := Er) (X := rsA t c i p rm c1 c2 (T13953 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 10240) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 4) (j := 11) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9031 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 39552) (Er := Er) (X := rsA t c i p rm c1 c2 (T13986 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 11264) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 3) (j := 12) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9032 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 41600) (Er := Er) (X := rsA t c i p rm c1 c2 (T14019 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 12288) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 2) (j := 13) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9033 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 43648) (Er := Er) (X := rsA t c i p rm c1 c2 (T14052 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 13312) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 1) (j := 14) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9034 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 45696) (Er := Er) (X := rsA t c i p rm c1 c2 (T14085 (t := t) F rc (T13582 (t := t) F rc m)) (nz1 i) sh mk g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 14336) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  refine vstep (n := 0) (j := 15) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9035 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 47744) (Er := Er) (X := Y) (Y := Y) (tstj (i := 15360) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun _ _ => rfl) ?_
  rfl

omit [Behind] in
set_option maxRecDepth 100000 in
theorem T14117_eq (F m m' i p rm c1 c2 u sh mk g : Nat) : rsA t c i p rm c1 c2 (T14117 (t := t) F (T12956 (t := t) F m) (T13582 (t := t) F (T12956 (t := t) F m) m')) u sh mk g c.nl =
    br (AluOp.apply (.setp .eq 32 false) [AluOp.apply (.add 32) [g, 1], c.g]) (rsA t c i p rm c1 c2 (T13582 (t := t) F (T12956 (t := t) F m) m') u sh mk (AluOp.apply (.add 32) [g, 1]) c.nl) (rsA t c i p rm c1 c2 (T14632 (t := t) F (T12956 (t := t) F m)) c.nl) := rfl
def hp1 (t : Thread k) : Nat := AluOp.apply (.add 32) [v10822 k t, 528]
omit [Behind] in
set_option maxRecDepth 100000 in
theorem T12956_eq (F m i p rm c1 c2 : Nat) : rsA t c i p rm c1 c2 (T12956 (t := t) F (m + 1)) c.nl = .tau (br (cl1 c.pb i) (rsA t c i p rm c1 c2 (T12962 (t := t) F (T12956 (t := t) F m) F) (nz1 i) (cl1 c.pb i) (hp1 t) (v2 k t) c.nl)
    (rsA t c i p rm c1 c2 (T12969 (t := t) F (T12956 (t := t) F m)) (nz1 i) (cl1 c.pb i) c.nl)) := rfl
omit [Behind] in
set_option maxRecDepth 100000 in
theorem T12962_eq (F m m' i p rm c1 c2 u u' a j : Nat) : rsA t c i p rm c1 c2 (T12962 (t := t) F (T12956 (t := t) F m) (m' + 1)) u u' a j c.nl = .tau (.act (.st (.sp .shared) 4 (dis 32 a 0) [0]) fun _ => br (AluOp.apply (.setp .lt 32 false) [j, 1024])
    (.act (.bar 6088) fun _ => rsA t c i p rm c1 c2 (T12969 (t := t) F (T12956 (t := t) F m)) u u' c.nl) (rsA t c i p rm c1 c2 (T12962 (t := t) F (T12956 (t := t) F m) m') u u' (AluOp.apply (.add 32) [a, 4096]) (AluOp.apply (.add 32) [j, 1024]) c.nl)) := rfl
/-- The way of the exact count, for a probed bin and a long row. -/
def big1 (c : RsP) (i : Nat) : Nat := AluOp.apply (.or 1) [c.nl, AluOp.apply (.setp .ne 32 false) [i, 1]]
/-- The place of a round's digit in the difference to the bin's base, and the digits above. -/
def sh1 (i : Nat) : Nat := AluOp.selp.apply [11, 0, AluOp.apply (.setp .eq 32 false) [i, 0]]
def mk1 (i : Nat) : Nat := AluOp.selp.apply [0, 4294965248, AluOp.apply (.setp .eq 32 false) [i, 0]]
/-- The exact count's trees, from the clearing of its counters on. -/
def bigT (t : Thread k) (F m : Nat) (c : RsP) (i p rm : Nat) : Tree := br (v52 k t) (.act (.st (.sp .shared) 4 (win k t + 1408) [0]) fun _ => .act (.st (.sp .shared) 4 (win k t + 1536) [0]) fun _ => rsD t c i p rm (T12985 (t := t) F (T12956 (t := t) F m)) c.nl) (rsD t c i p rm (T12985 (t := t) F (T12956 (t := t) F m)) c.nl)
def smlT (t : Thread k) (F m : Nat) (c : RsP) (i p rm c1 c2 : Nat) : Tree := br (AluOp.apply (.setp .eq 32 false) [c.g, 0])
  (rsA t c i p rm c1 c2 (T13582 (t := t) F (T12956 (t := t) F m) F) (nz1 i) (sh1 i) (mk1 i) 0 c.nl) (rsA t c i p rm c1 c2 (T14632 (t := t) F (T12956 (t := t) F m)) c.nl)
omit [Behind] in
set_option maxRecDepth 100000 in
theorem T12969_ex (F m i p rm c1 c2 u : Nat) : ∃ Y, rsA t c i p rm c1 c2 (T12969 (t := t) F (T12956 (t := t) F m)) (nz1 i) u c.nl = br (AluOp.apply (.not 1) [c.pb]) (br (big1 c i) (bigT t F m c i p rm) (smlT t F m c i p rm c1 c2)) Y := ⟨_, rfl⟩
theorem T12969_pb (F m i p rm c1 c2 u : Nat) (hpb : c.pb = 1) : rsA t c i p rm c1 c2 (T12969 (t := t) F (T12956 (t := t) F m)) (nz1 i) u c.nl = br (big1 c i) (bigT t F m c i p rm) (smlT t F m c i p rm c1 c2) := by
  obtain ⟨Y, e⟩ := T12969_ex (t := t) (c := c) F m i p rm c1 c2 u
  rw [e, show AluOp.apply (.not 1) [c.pb] = 0 by rw [hpb]; decide, br_zero rfl]
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat} {c : RsP}
include h hρ

/-- What stays when a phase writes only in the table from 528 on. -/
theorem S3.tab {L : Nat} {M M' : Mem} (hM : S3 k d h hρ L r M) (hp : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), (M' l).plain) (hs : ∀ l, (∀ t < 2048, l ∉ wd (blk h hρ r) (528 + 4 * t)) → M' l = M l) : S3 k d h hρ L r M' := by
  have key {l : Loc} (h1 : ∀ i, 528 ≤ i → i < 8720 → l ≠ sr (blk h hρ r) i) : M' l = M l := hs l fun t ht hl => by
    obtain ⟨j, hj, e⟩ := wd_mem.1 hl; exact h1 _ (by omega) (by omega) e
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun p hp' j hj => ?_⟩
  · rw [key fun i h1 h2 e => ?_]; exact hM.given l hl
    subst e; exact x3_given h hρ (r := r) (d := d) (.inl ⟨i, by omega, rfl⟩) hl
  · by_cases ht : ∃ t < 2048, l ∈ wd (blk h hρ r) (528 + 4 * t)
    · obtain ⟨t, ht, hl⟩ := ht; exact hp t ht l hl
    · rw [hs l fun t h1 h2 => ht ⟨t, h1, h2⟩]; exact hM.plain l hl
  · rw [key fun i h1 h2 e => by have := sr_inj e; omega]; exact hM.score p hp' j hj

omit [Behind] in
/-- **A phase that clears the table from 528 on.** -/
theorem Cta.clr {site B n b : Nat} {rd O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} (PT : Nat → Tree → Prop) (hpl : ∀ l, O l → (M l).plain) (hOt : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), O l)
    (free : ∀ q < 1024, Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => ∃ i < 2, l ∈ wd (blk h hρ r) (528 + 4 * (q + 1024 * i))) (fun _ => False) [] (0 + 1024 * 0) 0 (Ts q))
    (run : ∀ q < 1024, ∀ rd' : Nat → Loc → Prop, (∀ l, rd l → (∀ t < 2048, l ∉ wd (blk h hρ r) (528 + 4 * t)) → rd' q l) →
      Lw (eb h hρ r) M rd' q (fun es T => es = [.put (wd (blk h hρ r) (528 + 4 * q)) 0, .put (wd (blk h hρ r) (528 + 4 * (q + 1024))) 0] ∧ PT q T) B [] (Ts q)) (hPT : ∀ q T, PT q T → ∃ K, T = .act (.bar site) K)
    (next : ∀ (M' : Mem) (Ts' Ts'' : Nat → Tree), (∀ l, O l → (M' l).plain) → (∀ l, (∀ t < 2048, l ∉ wd (blk h hρ r) (528 + 4 * t)) → M' l = M l) → (∀ t < 2048, Holds4 M' (blk h hρ r) (528 + 4 * t) 0) → (∀ q < 1024, PT q (Ts' q) ∧ Ts'' q = (Ts' q).next []) →
      Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 1) Fin n (b + 1) M' Ts'') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 1) Fin (n + 1) b M Ts := by
  let lg (q : Nat) : List Eff := [.put (wd (blk h hρ r) (528 + 4 * q)) 0, .put (wd (blk h hρ r) (528 + 4 * (q + 1024))) 0]
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : ∃ i < 2, e = .put (wd (blk h hρ r) (528 + 4 * (q + 1024 * i))) 0 := by
    simp only [lg, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩
  refine Cta.phase (B := B + 1) (R := fun q l => ∃ i < 2, l ∈ wd (blk h hρ r) (528 + 4 * (q + 1024 * i))) (A := fun _ => False) (fun q es T => es = lg q ∧ PT q T) hpl (fun _ _ h => by cases h) (fun _ h => h.elim) free (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hpl' hs hO hput htick => ?_
  · refine Ww.lanes (P := fun q es T => es = lg q ∧ PT q T) (n := B) (fun q hq => ?_) fun q es T hT => by obtain ⟨K, e⟩ := hPT q T hT.2; rw [e]; exact rfl
    have hq1 : 32 * w + q < 1024 := by omega
    exact run _ hq1 _ fun l h1 h2 => ⟨h1, (fun h => by cases h), id, by simp, fun t' ht' _ ⟨i, hi, hl⟩ => h2 _ (by omega) hl⟩
  · rw [hP.1]; intro e he
    obtain ⟨i, hi, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => hOt _ (by omega) l hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨i, hi, rfl⟩ := mem hx; obtain ⟨i', hi', rfl⟩ := mem hy
      by_cases e : q + 1024 * i = q' + 1024 * i'
      · rw [e]; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · refine .inr ⟨⟨site, fun q hq => hPT q _ (hP q hq).2⟩, fun Ts'' hT'' => next M' Ts' Ts'' hpl' (fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_) (fun t ht j hj => ?_) fun q hq => ⟨(hP q hq).2, hT'' q hq⟩⟩
    · rw [(hP q hq).1] at hx
      obtain ⟨i, hi, rfl⟩ := mem hx; exact hl _ (by omega) hl'
    · have hm : Eff.put (wd (blk h hρ r) (528 + 4 * t)) 0 ∈ es (t % 1024) := by
        rw [(hP _ (by omega)).1]
        simp only [lg, List.mem_cons, List.not_mem_nil, or_false]
        obtain e | e : t = t % 1024 ∨ t = t % 1024 + 1024 := by omega
        · exact .inl (by rw [← e])
        · exact .inr (by rw [← e])
      exact hput _ (by omega) _ _ hm j _ (by simp [wd, hj])

omit [Behind] in
theorem hp1_eq (hr : r < 8) (hq : q < 1024) : dis 32 (hp1 (tb h hρ r q)) 0 = win k (tb h hρ r q) + (1280 + (528 + 4 * q)) ∧ dis 32 (AluOp.apply (.add 32) [hp1 (tb h hρ r q), 4096]) 0 = win k (tb h hρ r q) + (1280 + (528 + 4 * (q + 1024))) := by
  have hw := win_r h hρ (q := q) hr
  have h2 : v2 k (tb h hρ r q) = q := th_val h hq
  have e : hp1 (tb h hρ r q) = win k (tb h hρ r q) + (1280 + (528 + 4 * q)) := by
    rw [hp1, v10822, v54, v50, h2, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add, a_add]; omega
  rw [e]
  exact ⟨dis0 (by omega), by rw [a_add, Nat.mod_eq_of_lt (by omega), dis0 (by omega)]; omega⟩

/-- A round's clearing, run. -/
theorem Lw.clB {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {F m i p rm c1 c2 n : Nat} {es : List Eff} (hr : r < 8) (hq : q < 1024) (hF : 2 ≤ F) (hcl : cl1 c.pb i = 0)
    (hX : Lw (eb h hρ r) M rd q Q n (es ++ [.put (wd (blk h hρ r) (528 + 4 * q)) 0, .put (wd (blk h hρ r) (528 + 4 * (q + 1024))) 0]) (.act (.bar 6088) fun _ => rsA (tb h hρ r q) c i p rm c1 c2 (T12969 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m)) (nz1 i) (cl1 c.pb i) c.nl)) :
    Lw (eb h hρ r) M rd q Q (n + 5) es (rsA (tb h hρ r q) c i p rm c1 c2 (T12956 (t := tb h hρ r q) F (m + 1)) c.nl) := by
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
  obtain ⟨g1, g2⟩ := hp1_eq h hρ hr hq
  have h2 : v2 k (tb h hρ r q) = q := th_val h hq
  have hj : AluOp.apply (.add 32) [q, 1024] = q + 1024 := by rw [a_add]; omega
  rw [T12956_eq, br_zero hcl, T12962_eq, T12962_eq, g1, g2, h2, hj]
  refine Lw.tau (n := n + 4) (Lw.tau (n := n + 3) (Lw.stR h hρ (n := n + 2) (vs := [0]) (o := 528 + 4 * q) rfl (show 528 + 4 * q + 4 * 1 ≤ 156416 by omega) (.inl rfl) (show (528 + 4 * q) % 4 = 0 by omega) ?_))
  beta_reduce
  rw [br_pos (by rw [a_ltu, ind_ne]; omega)]
  refine Lw.tau (n := n + 1) (Lw.stR h hρ (n := n) (vs := [0]) (o := 528 + 4 * (q + 1024)) rfl (show 528 + 4 * (q + 1024) + 4 * 1 ≤ 156416 by omega) (.inl rfl) (show (528 + 4 * (q + 1024)) % 4 = 0 by omega) ?_)
  beta_reduce
  rw [br_zero (by rw [a_ltu, ind_eq]; omega)]
  simpa using hX
omit h hρ [Behind] in
theorem Free.bar {e : Env Reg Loc} {M1 : Mem} {I1 R A : Loc → Prop} {x : Fp} {B0 r0 s : Nat} {K : List Nat → Tree} : Free e M1 I1 R A x B0 r0 (.act (.bar s) K) := .inl rfl
/-- And whatever is told. -/
theorem Free.clB {M1 : Mem} {I1 R A : Loc → Prop} {x : Fp} {B0 r0 F m i p rm c1 c2 : Nat} (hr : r < 8) (hq : q < 1024) (hF : 2 ≤ F) (hcl : cl1 c.pb i = 0) (hR : ∀ i < 2, ∀ l ∈ wd (blk h hρ r) (528 + 4 * (q + 1024 * i)), R l) :
    Free (eb h hρ r q) M1 I1 R A x B0 r0 (rsA (tb h hρ r q) c i p rm c1 c2 (T12956 (t := tb h hρ r q) F (m + 1)) c.nl) := by
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
  obtain ⟨g1, g2⟩ := hp1_eq h hρ hr hq
  have h2 : v2 k (tb h hρ r q) = q := th_val h hq
  have hj : AluOp.apply (.add 32) [q, 1024] = q + 1024 := by rw [a_add]; omega
  rw [T12956_eq, br_zero hcl, T12962_eq, T12962_eq, g1, g2, h2, hj]
  refine (.inr (.inl ⟨st_intoR h hρ (vs := [0]) (o := 528 + 4 * q) rfl (show 528 + 4 * q + 4 * 1 ≤ 156416 by omega) (.inl rfl) (show (528 + 4 * q) % 4 = 0 by omega) fun i hi l hl => hR 0 (by omega) l ?_, fun _ _ => ?_⟩) : Free _ _ _ _ _ _ _ _ (.act _ _))
  · obtain rfl : i = 0 := by simpa using hi
    exact hl
  beta_reduce
  rw [br_pos (by rw [a_ltu, ind_ne]; omega)]
  refine (.inr (.inl ⟨st_intoR h hρ (vs := [0]) (o := 528 + 4 * (q + 1024)) rfl (show 528 + 4 * (q + 1024) + 4 * 1 ≤ 156416 by omega) (.inl rfl) (show (528 + 4 * (q + 1024)) % 4 = 0 by omega) fun i hi l hl => hR 1 (by omega) l ?_, fun _ _ => ?_⟩) : Free _ _ _ _ _ _ _ _ (.act _ _))
  · obtain rfl : i = 0 := by simpa using hi
    rwa [show 528 + 4 * (q + 1024) + 4 * 0 = 528 + 4 * (q + 1024 * 1) by omega] at hl
  beta_reduce
  have e : AluOp.apply (.setp .lt 32 false) [q + 1024, 1024] = 0 := by rw [a_ltu, ind_eq]; omega
  rw [br_zero e]
  exact Free.bar

omit h hρ in
/-- RECOVER1 with PROBE1's answer goes on to RESCAN1's second round. -/
theorem en1 {t : Thread k} {F L s n b0 ab g a0 a1 : Nat} (hp : probed b0) : T11538 (t := t) F L s n b0 g a1 ab (bs b0) 0 1 a0 = T12855 (t := t) F s n b0 (bs b0) 1 1 a0 a1 g (lgA L 1 1) (bsA t s) := by
  have hc2 := hp.2
  have h3 : c3 b0 = 1 := by
    unfold c2 at hc2; unfold c3; rw [a_eq, a_ltu, ind_or, ind_eq, not_or] at hc2
    rw [a_ne, a_gtu, show ind (511 % 2 ^ 32 < b0 % 2 ^ 32) = 1 from ite_eq_left (by omega), show ind (¬cX b0 % 2 ^ 32 = 0 % 2 ^ 32) = 1 from ite_eq_left hc2.2]; rfl
  rw [T11538_eq, br_zero hp.1, h3, T11632_eq]
  rfl

omit h hρ in
omit [Behind] in
/-- The digits that a probed bin's second round compares and counts. -/
theorem dg1 {w x : Nat} (hw : w + 1280 + 2 ^ 24 ≤ 2 ^ 32) (hx : x < 2 ^ 32) : AluOp.apply (.and 32) [x, mk1 1] = x / 2048 * 2048 ∧ dis 32 (AluOp.apply (.add 32) [w + 1280, AluOp.apply (.and 32) [AluOp.apply (.shl 32) [AluOp.apply (.shr 32 false) [x, sh1 1], 2], 8188]]) 528 = w + (1280 + (528 + 4 * (x % 2048))) := by
  have e1 : mk1 1 = (2 ^ 21 - 1) * 2 ^ 11 := by decide +kernel
  have e2 : sh1 1 = 0 := by decide +kernel
  constructor
  · rw [e1, a_and, and_mid]; omega
  · rw [e2, a_shr, show Nat.min (0 % 2 ^ 32) 32 = 0 from rfl, Nat.shiftRight_eq_div_pow, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_and, show 8188 = (2 ^ 11 - 1) * 2 ^ 2 from rfl, and_mid, a_add, Nat.mod_eq_of_lt (by omega)]
    exact (disp (j := 528) (by omega)).trans (by omega)

/-- The scores that count: of the bin `b`, in its sub-bin `x`. -/
noncomputable def cd1 (k : KLaunch) (d : KDecoded) (ρ L r b x p : Nat) : Prop := kb k d ρ L r p = b ∧ sb1 k d ρ L r b p = x
instance (ρ L r b x p : Nat) : Decidable (cd1 k d ρ L r b x p) := by unfold cd1; infer_instance
noncomputable def fd1 (k : KLaunch) (d : KDecoded) (ρ L r b p : Nat) : Nat := (ek (val k d ρ L (st L r + p)) - bs b) % 2048

theorem Lw.rcE1 {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {L b x p n j : Nat} {es : List Eff} {X : Tree} (hr : r < 8) (hb : b < 1024) (hp : probed b) (hx1 : x < 2 ^ 20) (hh : ∀ t < 2048, ∃ x < 2 ^ 32, Holds4 M (blk h hρ r) (528 + 4 * t) x)
    (hX : ∀ y < 2 ^ 32, Lw (eb h hρ r) M rd q Q n (es ++ gc (blk h hρ r) 528 (cd1 k d ρ L r b x) (fd1 k d ρ L r b) p y) X) :
    Lw (eb h hρ r) M rd q Q (n + 4) es (rcE (win k (tb h hρ r q) + 1280) b (bs b) (nz1 1) (mk1 1) (sh1 1) (2048 * x) j (val k d ρ L (TopK.st L r + p)) X) := by
  have hw := win_r h hρ (q := q) hr
  have hv := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := TopK.st L r + p)
  have hk : kb k d ρ L r p = sbn (val k d ρ L (TopK.st L r + p)) := kb_sbn
  simp only [gc, cd1, fd1, sb1, hk] at hX
  generalize val k d ρ L (TopK.st L r + p) = u at *
  have hsl := sbn_lt hv
  have no (hn : ¬(sbn u = b ∧ (ek u - bs b) / 2048 = x)) : Lw (eb h hρ r) M rd q Q n es X := by
    have := hX 0 (by decide)
    rwa [ite_eq_right hn, List.append_nil] at this
  refine Lw.kS ?_
  beta_reduce
  rw [bS_16 hv, k16_eq hv, a_ne, Nat.mod_eq_of_lt (show sbn u < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]
  refine Lw.br' (fun hc => ?_) fun hc => (no fun hn => ind_ne.1 hc hn.1).mono (by omega)
  have hc := not_not.1 (ind_eq.1 hc)
  obtain ⟨g1, g2⟩ := bs_in hv hc hp
  have g3 := ek_lt hv
  obtain ⟨d1, d2⟩ := dg1 (w := win k (tb h hρ r q)) (x := ek u - bs b) (by omega) (by omega)
  rw [show (AluOp.sub 32).apply [ek u, bs b] = ek u - bs b from sb_eq g1 g3, d1, d2, a_ne, show nz1 1 = 1 by decide +kernel, Nat.mod_eq_of_lt (show (ek u - bs b) / 2048 * 2048 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show 2048 * x < 2 ^ 32 by omega),
    show ∀ P [Decidable P], (AluOp.and 1).apply [1, ind P] = ind P from fun P _ => by unfold ind; split <;> decide]
  refine Lw.br' (fun hc2 => ?_) fun hc2 => (no fun hn => ind_ne.1 hc2 (by omega)).mono (by omega)
  have hc2 := not_not.1 (ind_eq.1 hc2)
  refine Lw.atomR h hρ (o := 528 + 4 * ((ek u - bs b) % 2048)) rfl (by omega) (by omega) (hh _ (by omega)) fun y hy => ?_
  have := hX y hy
  rwa [ite_eq_left ⟨hc, by omega⟩] at this
theorem Free.rcA {M1 : Mem} {I1 R A : Loc → Prop} {b bz u29 lo r' j u : Nat} {X : Tree} (hr : r < 8) (hA : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), A l) (hX : Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' X) :
    Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' (rcE (win k (tb h hρ r q) + 1280) b bz u29 (mk1 1) (sh1 1) lo j u X) := by
  have hw := win_r h hρ (q := q) hr
  refine Free.kS (Free.br' (fun _ => Free.br' (fun _ => ?_) fun _ => hX) fun _ => hX)
  rw [(dg1 (w := win k (tb h hρ r q)) (x := (AluOp.sub 32).apply [k16 u, bz]) (by omega) (by rw [a_sub]; unfold ofInt; omega)).2]
  exact .inr (.inl ⟨atom_intoR h hρ (o := 528 + 4 * ((AluOp.sub 32).apply [k16 u, bz] % 2048)) rfl (by omega) (by omega) fun l hl => ⟨hA _ (by omega) l hl, by simp⟩, fun _ _ => hX⟩)

omit h hρ in
/-- The loop's rounds. -/
def rcl (t : Thread k) (F m0 : Nat) (c : RsP) (p rm m g : Nat) : Tree := rsA t c 1 p rm 0 0 (T13582 (t := t) F (T12956 (t := t) F m0) m) (nz1 1) (sh1 1) (mk1 1) g c.nl
set_option maxRecDepth 100000 in
theorem rcl_eq {F m0 L p rm m i : Nat} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hcn : c.n = ln L r) (hg : c.g = sg L r) (hi : i < sg L r) :
    rcl (tb h hρ r q) F m0 c p rm (m + 1) i = .tau (TopK.vT (rcE (win k (tb h hρ r q) + 1280) c.b0 c.bz (nz1 1) (mk1 1) (sh1 1) p) (fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) q (min (ln L r - 16384 * i) 16384)
      (if i + 1 = sg L r then rsA (tb h hρ r q) c 1 p rm 0 0 (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m0)) c.nl else rcl (tb h hρ r q) F m0 c p rm m (i + 1)) 16 0) := by
  have hw := win_r h hρ (q := q) hr
  have h4 := sg_le (r := r) hL2.2
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have e1 : (AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [i, 14]] = ln L r - 16384 * i := by
    rw [hcn, a_shl, show Nat.min (14 % 2 ^ 32) 32 = 14 from rfl]
    exact (sb_eq (x := ln L r) (y := i * 2 ^ 14 % 2 ^ 32) (by omega) (by omega)).trans (by omega)
  have h2 : v2 k (tb h hρ r q) = q := th_val h hq
  have e2 : (AluOp.add 32).apply [(AluOp.add 32).apply [v50 k (tb h hρ r q), (AluOp.shl 32).apply [i, 15]], v1342 k (tb h hρ r q)] = win k (tb h hρ r q) + 1280 + 32768 * i + 2 * q := by
    rw [show v50 k (tb h hρ r q) = win k (tb h hρ r q) + 1280 from rfl, v1342, h2, a_shl, a_shl, show Nat.min (15 % 2 ^ 32) 32 = 15 from rfl, show Nat.min (1 % 2 ^ 32) 32 = 1 from rfl, a_add, a_add]; omega
  have key : rcl (tb h hρ r q) F m0 c p rm (m + 1) i = _ := T13582_eq (t := tb h hρ r q) (F := F) (m := m) (rc := T12956 (t := tb h hρ r q) F m0) (sh := sh1 1) (mk := mk1 1) (g := i) (y0 := win k (tb h hρ r q) + 1280 + 32768 * i + 2 * q) h2 hq (by rw [e1]; omega) (by omega) e2
  rw [key, e1]
  refine congrArg Tree.tau ?_
  rw [show (fun j => win k (tb h hρ r q) + 1280 + 32768 * i + 2 * q + 17024 + 2048 * j) = fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j from funext fun j => by omega]
  congr 1
  refine (T14117_eq F m0 m 1 p rm 0 0 (nz1 1) (sh1 1) (mk1 1) i).trans ?_
  have e4 : AluOp.apply (.add 32) [i, 1] = i + 1 := by rw [a_add]; omega
  rw [hg, e4, a_eq, show ind ((i + 1) % 2 ^ 32 = sg L r % 2 ^ 32) = ind (i + 1 = sg L r) from ind_iff (by omega)]
  split
  · rename_i hc; exact br_yes hc _ _
  · rename_i hc; exact br_not hc _ _

/-- The table of RESCAN1's last round for a probed bin: `H t` scores of the bin have the key `bs b0 + 2048 x + t`. -/
noncomputable def H1t (k : KLaunch) (d : KDecoded) (ρ L r b0 x t : Nat) : Nat := num (ln L r) fun p => sbn (val k d ρ L (st L r + p)) = b0 ∧ ek (val k d ρ L (st L r + p)) = bs b0 + 2048 * x + t
omit h hρ in
theorem H1t_eq {L r b0 x t : Nat} (hp : probed b0) (ht : t < 2048) : (num (ln L r) fun p => cd1 k d ρ L r b0 x p ∧ fd1 k d ρ L r b0 p = t) = H1t k d ρ L r b0 x t := num_congr fun p _ => by
  have hv := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := TopK.st L r + p)
  have hk : kb k d ρ L r p = sbn (val k d ρ L (TopK.st L r + p)) := kb_sbn
  unfold cd1 fd1 sb1; rw [hk]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; have := (bs_in hv h1 hp).1; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩

/-- **RESCAN1's count in the last round of a probed bin**, for a row of fewer than 131,072 scores or whatever sends the thread this way. -/
theorem cnt1 {F m0 L x rm B n b : Nat} {cf : Nat → RsP} {rd O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} (hF : 5 ≤ F) (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hc : ∀ q < 1024, (cf q).n = ln L r ∧ (cf q).g = sg L r ∧ (cf q).b0 < 1024 ∧ (cf q).b0 = (cf 0).b0 ∧ (cf q).bz = bs (cf 0).b0 ∧ (cf q).pb = 1 ∧ big1 (cf q) 1 ≠ 0) (hp : probed (cf 0).b0) (hx : x < 2 ^ 20)
    (hM : S3 k d h hρ L r M) (hpl : ∀ l, O l → (M l).plain) (hOt : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), O l ∧ rd l) (hrd : ∀ l, Ixs k d h hρ L r l → rd l) (h0 : ∀ t < 2048, Holds4 M (blk h hρ r) (528 + 4 * t) 0)
    (hT : ∀ q < 1024, Ts q = rsA (tb h hρ r q) (cf q) 1 (2048 * x) rm 0 0 (T12969 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m0)) (nz1 1) (cl1 1 1) (cf q).nl)
    (next : ∀ M' Ts, S3 k d h hρ L r M' → (∀ l, O l → (M' l).plain) → (∀ l, (∀ t < 2048, l ∉ wd (blk h hρ r) (528 + 4 * t)) → M' l = M l) → (∀ t < 2048, Holds4 M' (blk h hρ r) (528 + 4 * t) (H1t k d ρ L r (cf 0).b0 x t)) →
      (∀ q < 1024, Ts q = (rsA (tb h hρ r q) (cf q) 1 (2048 * x) rm 0 0 (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m0)) (cf q).nl).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 329) Fin n (b + 1) M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 329) Fin (n + 1) b M Ts := by
  have h4 := sg_le (r := r) hL2.2
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have hpos := (sg_pos hr hL2.1).1
  let Te (q : Nat) : Tree := rsA (tb h hρ r q) (cf q) 1 (2048 * x) rm 0 0 (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m0)) (cf q).nl
  have hT' (q : Nat) (hq : q < 1024) : Ts q = rcl (tb h hρ r q) F m0 (cf q) (2048 * x) rm F 0 := by
    obtain ⟨c1, c7, c2, c3, c4, c5, c6⟩ := hc q hq
    rw [hT q hq, T12969_pb F m0 1 _ rm 0 0 _ c5, br_pos c6]
    unfold smlT
    rw [c7, br_zero (by rw [a_eq, ind_eq]; omega)]; rfl
  have hoff {p j t : Nat} (hp : p < 8 * ((ln L r + 7) / 8)) (hj : j < 2) (ht : t < 2048) : sr (blk h hρ r) (17024 + 2 * p + j) ∉ wd (blk h hρ r) (528 + 4 * t) := fun hl => by
    obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega
  have hTe {q : Nat} : (Te q).rests ∧ (Te q).halts := ⟨rfl, rfl⟩
  have hlp (q : Nat) (hq : q < 1024) (m i : Nat) (hi : i < sg L r) := rcl_eq h hρ (c := cf q) (F := F) (m0 := m0) (p := 2048 * x) (rm := rm) (m := m) hr hq hL2 (hc q hq).1 (hc q hq).2.1 hi
  refine Cta.count h hρ (B := B + 328) (N := n) (o := 528) (K := 2048) (n := ln L r) (V := vz (sg L r) (ln L r)) (vz_cover (by omega)) (by omega) (cnd := cd1 k d ρ L r (cf 0).b0 x) (f := fd1 k d ρ L r (cf 0).b0) (fun p _ _ => Nat.mod_lt _ (by decide)) (by omega)
    hpl (fun _ _ h => by cases h) hOt h0 (fun q T => T = Te q) (fun q T e => by rw [e]; exact hTe.2) (.inl ⟨rfl, rfl⟩) (fun q hq => ?_) (fun q hq rd' hrd' => ?_) fun M' Ts' hpl' hs hh hP => ?_
  · rw [hT' q hq]
    exact (Free.vloop h hρ (c1 := 0) (r0 := 0) (fun m i hi => hlp q hq m i hi) (fun _ => rfl) (fun i j u r' X hX => Free.rcA h hρ hr (fun t ht l hl => ⟨t, ht, hl⟩) hX) (.inl rfl) F 0 hpos).up (by omega)
  · obtain ⟨c1, c7, c2, c3, c4, c5, c6⟩ := hc q hq
    rw [hT' q hq]
    have := Lw.vloop h hρ (M := M) (rd := rd') (Q := fun es T => Vs (gc (blk h hρ r) 528 (cd1 k d ρ L r (cf 0).b0 x) (fd1 k d ρ L r (cf 0).b0)) (vz (sg L r) (ln L r) q) es ∧ T = Te q) (lp := rcl (tb h hρ r q) F m0 (cf q) (2048 * x) rm)
      (g := gc (blk h hρ r) 528 (cd1 k d ρ L r (cf 0).b0 x) (fd1 k d ρ L r (cf 0).b0)) (Pd := fun es => ∀ x ∈ es, ∀ l ∈ x.locs, ¬Ixs k d h hρ L r l) (c0 := 4) (n0 := 0) hq hL2 (fun m i hi => hlp q hq m i hi) hM (fun es p x _ hP y hy => (List.mem_append.1 hy).elim (hP y) fun hy l hl => ?_)
      (fun l hl => ⟨hrd' l (hrd l hl) (fun h => by cases h) fun t ht hl' => ?_, fun es hP x hx hl' => hP x hx l hl' hl⟩) (fun i hi j hj hlt n' es X _ hX => ?_) (fun es _ hs => .stop ⟨hs, rfl⟩ hTe.1) (sg L r - 1) 0 [] [] F (by omega) (by omega) (by simp) Vs.nil rfl
    · exact this.mono (by omega)
    · unfold gc at hy; split at hy
      · rw [List.mem_singleton.1 hy] at hl; rintro ⟨p', h1, j, h2, rfl⟩; exact hoff h1 h2 (Nat.mod_lt _ (by decide)) hl
      · cases hy
    · obtain ⟨p, h1, j, h2, rfl⟩ := hl; exact hoff h1 h2 ht hl'
    · rw [c4, c3]; rw [c3] at c2
      exact Lw.rcE1 h hρ hr c2 hp hx (fun t ht => ⟨0, by decide, h0 t ht⟩) hX
  · refine .inr ⟨⟨7784, fun q hq => by rw [hP q hq]; exact rs_arr0⟩, fun Ts'' hT'' => next M' Ts'' (hM.tab h hρ (fun t ht l hl => hpl' l (hOt t ht l hl).1) hs) hpl' hs (fun t ht => ?_) fun q hq => by rw [hT'' q hq, hP q hq]⟩
    have := hh t ht; rwa [H1t_eq hp ht] at this

set_option maxRecDepth 100000 in
/-- **From PROBE1's answer to RESCAN1's cleared table.** -/
theorem clr1 {F L s b0 ab g x rm B n b : Nat} {rd O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} (hF : 3 ≤ F) (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hp : probed b0)
    (hx : x < 2 ^ 20) (hrm : rm < 2 ^ 32) (hpl : ∀ l, O l → (M l).plain) (hOt : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), O l) (hrd : ∀ l, l ∈ wd (blk h hρ r) 384 ∨ l ∈ wd (blk h hρ r) 388 → rd l) (h1 : Holds4 M (blk h hρ r) 384 (2048 * x)) (h2 : Holds4 M (blk h hρ r) 388 rm)
    (hT : ∀ q < 1024, Ts q = (T11536 (t := tb h hρ r q) F L s (ln L r) b0 g ab (bs b0)).next [])
    (next : ∀ M' Ts, (∀ l, O l → (M' l).plain) → (∀ l, (∀ t < 2048, l ∉ wd (blk h hρ r) (528 + 4 * t)) → M' l = M l) → (∀ t < 2048, Holds4 M' (blk h hρ r) (528 + 4 * t) 0) →
      (∀ q < 1024, Ts q = rsA (tb h hρ r q) (rsc r q s (ln L r) b0 (bs b0) 1 g (bsA (tb h hρ r q) s) (AluOp.apply (.not 1) [lgA L 1 1])) 1 (2048 * x) rm 0 0 (T12969 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F (F - 1))) (nz1 1) (cl1 1 1) (AluOp.apply (.not 1) [lgA L 1 1])) → Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 12) Fin n (b + 1) M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 12) Fin (n + 1) b M Ts := by
  have hln := ln_le (r := r) hL2.2
  obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
  have hcl : cl1 1 1 = 0 := by decide +kernel
  let cf (q : Nat) : RsP := rsc r q s (ln L r) b0 (bs b0) 1 g (bsA (tb h hρ r q) s) (AluOp.apply (.not 1) [lgA L 1 1])
  let Te (q : Nat) : Tree := .act (.bar 6088) fun _ => rsA (tb h hρ r q) (cf q) 1 (2048 * x) rm 0 0 (T12969 (t := tb h hρ r q) (m + 1) (T12956 (t := tb h hρ r q) (m + 1) m)) (nz1 1) (cl1 1 1) (cf q).nl
  refine Cta.clr h hρ (site := 6088) (B := B + 11) (PT := fun q T => T = Te q) hpl hOt (fun q hq => ?_) (fun q hq rd' hrd' => ?_) (fun q T e => ⟨_, e⟩) fun M' Ts' Ts'' hp' hs' h0 hP => next M' Ts'' hp' hs' h0 fun q hq => by rw [(hP q hq).2, (hP q hq).1]; rfl
  · rw [hT q hq, T11536_next]
    refine .inr (.inl ⟨trivial, fun a _ => ?_⟩)
    beta_reduce; rw [en1 hp]
    obtain ⟨U, u1, u2⟩ := T12855_mp h hρ (F := m + 1) (s := s) (n := ln L r) (b0 := b0) (bz := bs b0) (pb := 1) (i := 1) (p := (a.getD 0 0)) (rm := (a.getD 1 0)) (g := g) (lg := lgA L 1 1) (bs := bsA (tb h hρ r q) s) hr hq
    exact u1.free (u2.free (Free.clB h hρ hr hq (by omega) hcl fun i hi l hl => ⟨i, hi, hl⟩))
  · rw [hT q hq, T11536_next]
    have hw := win_r h hρ (q := q) hr
    have hr4 {i : Nat} (hi : i < 2) : ∀ l ∈ wd (blk h hρ r) (384 + 4 * i), rd' q l := fun l hl => hrd' l (hrd l (by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact .inl hl
      · exact .inr hl)) fun t _ => wd_disj (o := 384 + 4 * i) (o' := 528 + 4 * t) (by omega) l hl
    refine Lw.ldR h hρ (n := B + 10) (o := 384) (m := 2) (x := fun i => if i = 0 then 2048 * x else rm) (by omega) (by omega) (by omega) (by omega) (fun i hi => ?_) (fun i hi l hl => ⟨hr4 hi l hl, by simp⟩) ?_
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨h1, by simp; omega⟩
      · exact ⟨h2, by simpa using hrm⟩
    simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, ite_true, one_ne_zero, ite_false]
    rw [en1 hp]
    obtain ⟨U, u1, u2⟩ := T12855_mp h hρ (F := m + 1) (s := s) (n := ln L r) (b0 := b0) (bz := bs b0) (pb := 1) (i := 1) (p := 2048 * x) (rm := rm) (g := g) (lg := lgA L 1 1) (bs := bsA (tb h hρ r q) s) hr hq
    exact (u1.run (u2.run (Lw.clB h hρ (n := 0) hr hq (by omega) hcl (.stop ⟨rfl, rfl⟩ rfl)))).mono (by omega)
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.clr1
#print axioms Lachesis.TopK.cnt1
