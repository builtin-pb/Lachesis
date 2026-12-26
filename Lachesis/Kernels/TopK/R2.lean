import Kernels.TopK.R1

/-! # RESCAN1's exact count for a probed bin of a long row -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

section
variable {t : Thread k}
/-- RESCAN1's turn in the exact count: a score of a greater key than the range's is listed from the front, one of the range from the back and counted. -/
def bgT (w lo u : Nat) (K : Tree) : Tree := .act (.atom (.alu (.add 32)) (dis 32 ((AluOp.add 32).apply [w + 1280, (AluOp.shl 32).apply [(AluOp.sub 32).apply [k16 u, lo], 2]]) 528) 1) fun _ => K
def bgH (w pl : Nat) (K : Tree) : Tree := .act (.atom (.alu (.add 32)) (w + 1408) 1) fun a => br ((AluOp.setp Cmp.gt 32 false).apply [a.getD 0 0, 2047]) (.act (.atom .exch (dis 32 ((AluOp.add 32).apply [w + 1280, (AluOp.shl 32).apply [a.getD 0 0, 2]]) 148096) pl) fun _ => K) K
def bgL (w lo pl u : Nat) (K : Tree) : Tree := br ((AluOp.setp Cmp.lt 32 false).apply [k16 u, lo]) (.act (.atom (.alu (.add 32)) (w + 1536) 1) fun a => br ((AluOp.setp Cmp.gt 32 false).apply [a.getD 0 0, 2047]) (.act (.atom .exch (dis 32 ((AluOp.sub 32).apply [w + 1280, (AluOp.shl 32).apply [a.getD 0 0, 2]]) 156284) pl) fun _ => bgT w lo u K) (bgT w lo u K)) K
def bgE (w lo hi pl u : Nat) (K : Tree) : Tree := br ((AluOp.setp Cmp.le 32 false).apply [k16 u, hi]) (bgH w pl K) (bgL w lo pl u K)
def bgE' (w lo hi pl u : Nat) (K : Tree) : Tree := br ((AluOp.setp Cmp.gt 32 false).apply [k16 u, hi]) (bgL w lo pl u K) (bgH w pl K)
theorem bgE_flip (w lo hi pl u : Nat) (K : Tree) : bgE' w lo hi pl u K = bgE w lo hi pl u K := (br_flip _ _).symm
variable {c : RsP}
set_option maxRecDepth 100000 in
theorem T12991_eq {F m : Nat} {rc : Fn25} {i p rm lo hi g y0 pl q : Nat} (h2 : v2 k t = q) (hq : q < 1024) (hn : ((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]) < 2 ^ 32) (hy : y0 + 82560 < 2 ^ 32) (hp : ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) = y0) (hpl : ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) = pl) (hpl2 : pl + 16384 < 2 ^ 32) :
    rsD t c i p rm (T12991 (t := t) F rc (m + 1)) lo hi g c.nl = .tau (vT (fun j => bgE (win k t) lo hi (pl + 1024 * j)) (fun j => y0 + 17024 + 2048 * j) q (min ((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]) 16384) (rsD t c i p rm (T13543 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g c.nl) 16 0) := by
  refine congrArg Tree.tau ?_
  let Y := rsD t c i p rm (T13543 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g c.nl
  refine vstep (n := 15) (j := 0) (tst := (AluOp.setp Cmp.le 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), v2 k t]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 17024) (Er := fun a K => bgE (win k t) lo hi ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) (a.getD 0 0) K) (X := rsD t c i p rm (T13033 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tst0 h2 hn hq) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [hpl]; rfl) ?_
  refine vstep (n := 14) (j := 1) (tst := (AluOp.setp Cmp.ge 32 false).apply [v1104 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 19072) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 1024]) (a.getD 0 0) K) (X := rsD t c i p rm (T13067 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 1024) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 1024] = pl + 1024 * 1 by rw [a_add]; omega]) ?_
  refine vstep (n := 13) (j := 2) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9022 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 21120) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 2048]) (a.getD 0 0) K) (X := rsD t c i p rm (T13101 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 2048) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 2048] = pl + 1024 * 2 by rw [a_add]; omega]) ?_
  refine vstep (n := 12) (j := 3) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9023 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 23168) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 3072]) (a.getD 0 0) K) (X := rsD t c i p rm (T13135 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 3072) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 3072] = pl + 1024 * 3 by rw [a_add]; omega]) ?_
  refine vstep (n := 11) (j := 4) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9024 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 25216) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 4096]) (a.getD 0 0) K) (X := rsD t c i p rm (T13169 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 4096) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 4096] = pl + 1024 * 4 by rw [a_add]; omega]) ?_
  refine vstep (n := 10) (j := 5) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9025 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 27264) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 5120]) (a.getD 0 0) K) (X := rsD t c i p rm (T13203 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 5120) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 5120] = pl + 1024 * 5 by rw [a_add]; omega]) ?_
  refine vstep (n := 9) (j := 6) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9026 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 29312) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 6144]) (a.getD 0 0) K) (X := rsD t c i p rm (T13237 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 6144) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 6144] = pl + 1024 * 6 by rw [a_add]; omega]) ?_
  refine vstep (n := 8) (j := 7) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9027 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 31360) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 7168]) (a.getD 0 0) K) (X := rsD t c i p rm (T13271 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 7168) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 7168] = pl + 1024 * 7 by rw [a_add]; omega]) ?_
  refine vstep (n := 7) (j := 8) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9028 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 33408) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 8192]) (a.getD 0 0) K) (X := rsD t c i p rm (T13305 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 8192) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 8192] = pl + 1024 * 8 by rw [a_add]; omega]) ?_
  refine vstep (n := 6) (j := 9) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9029 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 35456) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 9216]) (a.getD 0 0) K) (X := rsD t c i p rm (T13339 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 9216) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 9216] = pl + 1024 * 9 by rw [a_add]; omega]) ?_
  refine vstep (n := 5) (j := 10) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9030 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 37504) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 10240]) (a.getD 0 0) K) (X := rsD t c i p rm (T13373 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 10240) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 10240] = pl + 1024 * 10 by rw [a_add]; omega]) ?_
  refine vstep (n := 4) (j := 11) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9031 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 39552) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 11264]) (a.getD 0 0) K) (X := rsD t c i p rm (T13407 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 11264) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 11264] = pl + 1024 * 11 by rw [a_add]; omega]) ?_
  refine vstep (n := 3) (j := 12) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9032 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 41600) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 12288]) (a.getD 0 0) K) (X := rsD t c i p rm (T13441 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 12288) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 12288] = pl + 1024 * 12 by rw [a_add]; omega]) ?_
  refine vstep (n := 2) (j := 13) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9033 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 43648) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 13312]) (a.getD 0 0) K) (X := rsD t c i p rm (T13475 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 13312) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 13312] = pl + 1024 * 13 by rw [a_add]; omega]) ?_
  refine vstep (n := 1) (j := 14) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9034 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 45696) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 14336]) (a.getD 0 0) K) (X := rsD t c i p rm (T13509 (t := t) F rc (T12991 (t := t) F rc m)) lo hi g ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384]) ((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]) ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) c.nl) (Y := Y) (tstj (i := 14336) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 14336] = pl + 1024 * 14 by rw [a_add]; omega]) ?_
  refine vstep (n := 0) (j := 15) (tst := (AluOp.setp Cmp.ge 32 false).apply [v9035 k t, ((AluOp.min 32 false).apply [((AluOp.sub 32).apply [c.n, (AluOp.shl 32).apply [g, 14]]), 16384])]) (adr := dis 32 ((AluOp.add 32).apply [(AluOp.add 32).apply [v50 k t, (AluOp.shl 32).apply [g, 15]], v1342 k t]) 47744) (Er := fun a K => bgE' (win k t) lo hi ((AluOp.add 32).apply [((AluOp.add 32).apply [v2 k t, (AluOp.shl 32).apply [g, 14]]), 15360]) (a.getD 0 0) K) (X := Y) (Y := Y) (tstj (i := 15360) h2 hn hq rfl (by omega) (by omega) (by omega)) (by rw [hp]; exact disI (by push_cast; omega) (by omega)) (fun a K => by beta_reduce; rw [bgE_flip, hpl, show (AluOp.add 32).apply [pl, 15360] = pl + 1024 * 15 by rw [a_add]; omega]) ?_
  rfl

set_option maxRecDepth 100000 in
theorem T13543_eq (F m m' i p rm lo hi g : Nat) : rsD t c i p rm (T13543 (t := t) F (T12956 (t := t) F m) (T12991 (t := t) F (T12956 (t := t) F m) m')) lo hi g c.nl = br (AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [g, 1], c.g])
    (rsD t c i p rm (T13546 (t := t) F (T12956 (t := t) F m)) lo c.nl) (rsD t c i p rm (T12991 (t := t) F (T12956 (t := t) F m) m') lo hi (AluOp.apply (.add 32) [g, 1]) c.nl) := rfl
set_option maxRecDepth 100000 in
theorem T12985_next (F m i p rm : Nat) : (rsD t c i p rm (T12985 (t := t) F (T12956 (t := t) F m)) c.nl).next [] = br (AluOp.apply (.setp .eq 32 false) [c.g, 0])
    (rsD t c i p rm (T12991 (t := t) F (T12956 (t := t) F m) F) (AluOp.apply (.add 32) [p, c.bz]) (AluOp.apply (.add 32) [AluOp.apply (.add 32) [p, c.bz], 2047]) 0 c.nl) (rsD t c i p rm (T13546 (t := t) F (T12956 (t := t) F m)) (AluOp.apply (.add 32) [p, c.bz]) c.nl) := by
  unfold rsD T12985
  dsimp only [Tree.next]
theorem T12985_bar {F m i p rm : Nat} : ∃ K, rsD t c i p rm (T12985 (t := t) F (T12956 (t := t) F m)) c.nl = .act (.bar 6192) K := ⟨_, rfl⟩
theorem T13546_bar {F m i p rm lo : Nat} : ∃ K, rsD t c i p rm (T13546 (t := t) F (T12956 (t := t) F m)) lo c.nl = .act (.bar 6752) K := ⟨_, rfl⟩
theorem T13546_next (F m i p rm lo : Nat) : (rsD t c i p rm (T13546 (t := t) F (T12956 (t := t) F m)) lo c.nl).next [] = rsD t c i p rm (T13548 (t := t) F (T12956 (t := t) F m) F) lo (v2 k t) c.nl := rfl
/-- A thread's word of the table goes on, or is cleared where its key is not of the bin. -/
def zbT (w b0 s j : Nat) (W : Tree) : Tree := .act (.pick cvS [unk s]) fun a => br ((AluOp.setp Cmp.eq 32 false).apply [b0, scB (a.getD 0 0)]) (.act (.st (.sp .shared) 4 (dis 32 ((AluOp.add 32).apply [w + 1280, (AluOp.shl 32).apply [j, 2]]) 528) [0]) fun _ => W) W
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem T13548_eq (F m m' i p rm lo j : Nat) : rsD t c i p rm (T13548 (t := t) F (T12956 (t := t) F m) (m' + 1)) lo j c.nl = .tau (zbT (win k t) c.b0 (AluOp.apply (.add 32) [j, lo]) j
    (br (AluOp.apply (.setp .lt 32 false) [j, 1024]) (.act (.ld (.sp .shared) 4 1 (win k t + 1408)) fun a => .act (.ld (.sp .shared) 4 1 (win k t + 1536)) fun a1 => rsA t c i p rm (a1.getD 0 0) (a.getD 0 0) (T14632 (t := t) F (T12956 (t := t) F m)) c.nl)
      (rsD t c i p rm (T13548 (t := t) F (T12956 (t := t) F m) m') lo (AluOp.apply (.add 32) [j, 1024]) c.nl))) := rfl
end

/-! ## Turns of any kind of answer -/

/-- The log of the turns of the places `l`, each told what it is told. -/
def VsG {β : Type} (g : Nat → β → List Eff) (l : List Nat) (es : List Eff) : Prop := ∃ y : Nat → β, es = l.flatMap fun p => g p (y p)
theorem VsG.nil {β : Type} [Inhabited β] {g : Nat → β → List Eff} : VsG g [] [] := ⟨fun _ => default, rfl⟩
theorem VsG.step {β : Type} {g : Nat → β → List Eff} {l : List Nat} {es : List Eff} (h : VsG g l es) {i : Nat} (hi : i ∉ l) (x : β) : VsG g (l ++ [i]) (es ++ g i x) := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨fun j => if j = i then x else y j, ?_⟩
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  beta_reduce
  rw [ite_eq_left (rfl : i = i)]
  congr 1
  exact List.flatMap_congr fun j hj => by beta_reduce; rw [ite_eq_right (fun e : j = i => hi (e ▸ hj))]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q : Nat}
include h hρ
/-- The visits of a stage from the `j`-th on: `g` is what a visit logs. -/
theorem Lw.vTG {β : Type} {E : Nat → Nat → Tree → Tree} {a : Nat → Nat} {g : Nat → β → List Eff} {Pd : List Eff → Prop} {L i m c0 n0 : Nat} {X : Tree} (hq : q < 1024) (hi : i < 4) (ha : ∀ j < 16, a j = win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + 1024 * j + q)))) (hm : m = min (ln L r - 16384 * i) 16384)
    (hM : S3 k d h hρ L r M) (hPd : ∀ es p x, p < ln L r → Pd es → Pd (es ++ g p x)) (hrd : ∀ l, Ixs k d h hρ L r l → rd q l ∧ ∀ es, Pd es → ∀ x ∈ es, l ∉ x.locs)
    (hE : ∀ j < 16, 16384 * i + 1024 * j + q < ln L r → ∀ n' es X, Pd es → (∀ x : β, Lw (eb h hρ r) M rd q Q n' (es ++ g (16384 * i + 1024 * j + q) x) X) → Lw (eb h hρ r) M rd q Q (n' + c0) es (E j (val k d ρ L (TopK.st L r + (16384 * i + 1024 * j + q))) X)) :
    ∀ (n' j : Nat) (l : List Nat) (es : List Eff), n' + j = 16 → Pd es → VsG g l es → (∀ p ∈ l, p ∉ sg1 (ln L r) i q j) → (∀ es, Pd es → VsG g (l ++ sg1 (ln L r) i q j) es → Lw (eb h hρ r) M rd q Q n0 es X) →
      Lw (eb h hρ r) M rd q Q (n0 + (c0 + 1) * n') es (TopK.vT E a q m X n' j)
  | 0, j, l, es, hj, hP, hs, hl, hX => by
    rw [show j = 16 by omega, show sg1 (ln L r) i q 16 = [] from rfl, List.append_nil] at hX
    exact (hX es hP hs).mono (by omega)
  | n' + 1, j, l, es, hj, hP, hs, hl, hX => by
    unfold TopK.vT
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := ind_eq.1 hc
      have hp1 : 16384 * i + 1024 * j + q < ln L r := by omega
      have e := sg1_step (q := q) (show j < 16 by omega) hp1
      rw [e] at hl hX
      obtain ⟨g1, g2⟩ := staged1 h hρ (ps := polled es) hM (p := 16384 * i + 1024 * j + q) (by omega)
      rw [show n0 + (c0 + 1) * (n' + 1) = n0 + (c0 + 1) * n' + c0 + 1 by ring]
      refine Lw.ldH h hρ (ha j (by omega)) (by omega) (by omega) g1 (fun l' hl' => ⟨(hrd l' (g2 l' hl')).1, (hrd l' (g2 l' hl')).2 es hP⟩) ?_
      refine hE j (by omega) hp1 _ es _ hP fun x => ?_
      refine Lw.vTG hq hi ha hm hM hPd hrd hE n' (j + 1) _ _ (by omega) (hPd _ _ _ hp1 hP) (hs.step (fun hm => hl _ hm (.head _)) x) (fun p hp h3 => ?_) fun es' hP' hs' => hX es' hP' (by simpa using hs')
      rcases List.mem_append.1 hp with hp | hp
      · exact hl p hp (.tail _ h3)
      · have := List.mem_singleton.1 hp
        obtain ⟨_, _, _, h3⟩ := sg1_mem.1 h3; omega
    · have hc := ind_ne.1 hc
      have e : sg1 (ln L r) i q j = [] := List.filter_eq_nil_iff.2 fun p hp => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp; have := List.mem_range.1 he; simp; omega
      rw [e, List.append_nil] at hX
      exact (hX es hP hs).mono (by omega)

/-- A loop over the stages, each sixteen visits, run. -/
theorem Lw.vloopG {β : Type} {lp : Nat → Nat → Tree} {Z : Tree} {E : Nat → Nat → Nat → Tree → Tree} {g : Nat → β → List Eff} {Pd : List Eff → Prop} {L c0 n0 : Nat} (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19)
    (hlp : ∀ m, ∀ i < sg L r, lp (m + 1) i = .tau (TopK.vT (E i) (fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) q (min (ln L r - 16384 * i) 16384) (if i + 1 = sg L r then Z else lp m (i + 1)) 16 0))
    (hM : S3 k d h hρ L r M) (hPd : ∀ es p x, p < ln L r → Pd es → Pd (es ++ g p x)) (hrd : ∀ l, Ixs k d h hρ L r l → rd q l ∧ ∀ es, Pd es → ∀ x ∈ es, l ∉ x.locs)
    (hE : ∀ i < 4, ∀ j < 16, 16384 * i + 1024 * j + q < ln L r → ∀ n' es X, Pd es → (∀ x : β, Lw (eb h hρ r) M rd q Q n' (es ++ g (16384 * i + 1024 * j + q) x) X) → Lw (eb h hρ r) M rd q Q (n' + c0) es (E i j (val k d ρ L (TopK.st L r + (16384 * i + 1024 * j + q))) X))
    (hZ : ∀ es, Pd es → VsG g (vz (sg L r) (ln L r) q) es → Lw (eb h hρ r) M rd q Q n0 es Z) :
    ∀ (m' i : Nat) (l : List Nat) (es : List Eff) (F : Nat), i + (m' + 1) = sg L r → m' + 1 ≤ F → Pd es → VsG g l es → l = vz i (ln L r) q → Lw (eb h hρ r) M rd q Q (n0 + (16 * c0 + 17) * (m' + 1)) es (lp F i) := by
  have h4 := sg_le (r := r) hL2.2
  intro m'
  induction m' with
  | zero => ?_
  | succ m' ih => ?_
  all_goals
    intro i l es F hm hF hP hs hl
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [hlp F i (by omega)]
    have e1 : vz (i + 1) (ln L r) q = l ++ sg1 (ln L r) i q 0 := by rw [hl]; unfold vz; rw [List.range_succ, List.flatMap_append]; simp
    have hno : ∀ p ∈ l, p ∉ sg1 (ln L r) i q 0 := fun p hp h3 => by
      rw [hl] at hp; obtain ⟨_, _, _, _, _, h1⟩ := vz_mem.1 hp; obtain ⟨_, _, _, h2⟩ := sg1_mem.1 h3; omega
    have rt {n1 : Nat} {X : Tree} (hX : ∀ es, Pd es → VsG g (vz (i + 1) (ln L r) q) es → Lw (eb h hρ r) M rd q Q n1 es X) : Lw (eb h hρ r) M rd q Q (n1 + (16 * c0 + 17)) es (.tau (TopK.vT (E i) (fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) q (min (ln L r - 16384 * i) 16384) X 16 0)) := by
      refine .tau (n := n1 + (16 * c0 + 16)) ((Lw.vTG h hρ (c0 := c0) (n0 := n1) hq (by omega) (fun j _ => by ring) rfl hM hPd hrd (hE i (by omega)) 16 0 l es rfl hP hs hno fun es' hP' hs' => hX es' hP' (by rw [e1]; exact hs')).mono (by ring_nf; omega))
  · rw [ite_eq_left (by omega)]
    exact (rt (n1 := n0) fun es' hP' hs' => hZ es' hP' (by rwa [show sg L r = i + 1 by omega])).mono (by omega)
  · rw [ite_eq_right (by omega)]
    exact (rt (n1 := n0 + (16 * c0 + 17) * (m' + 1)) fun es' hP' hs' => ih (i + 1) _ es' F (by omega) (by omega) hP' hs' rfl).mono (by ring_nf; omega)

end

/-- The exact key of the score at place `p` of the block. -/
def kp (k : KLaunch) (d : KDecoded) (ρ L r p : Nat) : Nat := ek (val k d ρ L (st L r + p))
/-- What a turn of the exact count logs: its ticket `y.1`, what lay in its slot `y.2.1`, what the table's word had `y.2.2`. -/
def gb2 (k : KLaunch) (d : KDecoded) (ρ c L r lo p : Nat) (y : Nat × Nat × Nat) : List Eff :=
  if lo + 2047 < kp k d ρ L r p then .tick (wd c 128) (.alu (.add 32)) 1 y.1 :: if y.1 < 2048 then [.tick (wd c (148096 + 4 * y.1)) .exch p y.2.1] else []
  else if lo ≤ kp k d ρ L r p then (.tick (wd c 256) (.alu (.add 32)) 1 y.1 :: if y.1 < 2048 then [.tick (wd c (156284 - 4 * y.1)) .exch p y.2.1] else []) ++ [.tick (wd c (528 + 4 * (kp k d ρ L r p - lo))) (.alu (.add 32)) 1 y.2.2] else []

/-- Whatever a turn logs is an atomic at one of these words. -/
theorem gb2_mem {ρ c L r lo p : Nat} {y : Nat × Nat × Nat} {e : Eff} (he : e ∈ gb2 k d ρ c L r lo p y) : ∃ o op a v, e = .tick (wd c o) op a v ∧ o % 4 = 0 ∧ (o = 128 ∨ o = 256 ∨ 528 ≤ o ∧ o < 8720 ∨ 148096 ≤ o ∧ o < 156288 ∧ op = .exch ∧ a = p) := by
  unfold gb2 at he
  split at he
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨128, _, _, _, rfl, by omega, .inl rfl⟩
    · split at he
      · rw [List.mem_singleton.1 he]; exact ⟨_, _, _, _, rfl, by omega, .inr (.inr (.inr ⟨by omega, by omega, rfl, rfl⟩))⟩
      · cases he
  · split at he
    · rcases List.mem_append.1 he with he | he
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨256, _, _, _, rfl, by omega, .inr (.inl rfl)⟩
        · split at he
          · rw [List.mem_singleton.1 he]; exact ⟨_, _, _, _, rfl, by omega, .inr (.inr (.inr ⟨by omega, by omega, rfl, rfl⟩))⟩
          · cases he
      · rw [List.mem_singleton.1 he]; exact ⟨_, _, _, _, rfl, by omega, .inr (.inr (.inl ⟨by omega, by omega⟩))⟩
    · cases he

theorem ticksAt_one {c o o' : Nat} {op : AtomOp} {a v : Nat} (l : List Eff) : ticksAt (wd c o) (.tick (wd c o') op a v :: l) = (if o' = o then [(op, a, v)] else []) ++ ticksAt (wd c o) l := by
  unfold ticksAt
  by_cases e : o' = o
  · subst e; rw [ite_eq_left rfl]; simp
  · have : wd c o' ≠ wd c o := fun h => e (wd_inj h)
    rw [ite_eq_right e]; simp [this]

/-- The two counters' answers; how often a word of the table is added to; what is exchanged into a slot. -/
theorem ticks_gb {ρ c L r lo : Nat} {y : Nat → Nat × Nat × Nat} : ∀ {l : List Nat},
    ticksAt (wd c 128) (l.flatMap fun p => gb2 k d ρ c L r lo p (y p)) = (l.filter fun p => lo + 2047 < kp k d ρ L r p).map (fun p => (.alu (.add 32), 1, (y p).1)) ∧
    ticksAt (wd c 256) (l.flatMap fun p => gb2 k d ρ c L r lo p (y p)) = (l.filter fun p => lo ≤ kp k d ρ L r p ∧ kp k d ρ L r p ≤ lo + 2047).map (fun p => (.alu (.add 32), 1, (y p).1)) ∧
    ∀ t < 2048, (ticksAt (wd c (528 + 4 * t)) (l.flatMap fun p => gb2 k d ρ c L r lo p (y p))).length = (l.filter fun p => kp k d ρ L r p = lo + t).length ∧ ∀ z ∈ ticksAt (wd c (528 + 4 * t)) (l.flatMap fun p => gb2 k d ρ c L r lo p (y p)), z.1 = .alu (.add 32) ∧ z.2.1 = 1
  | [] => ⟨rfl, rfl, fun t _ => ⟨rfl, by intro z hz; cases hz⟩⟩
  | p :: l => by
    obtain ⟨i1, i2, i3⟩ := ticks_gb (ρ := ρ) (c := c) (L := L) (r := r) (lo := lo) (y := y) (l := l)
    simp only [List.flatMap_cons, ticksAt_append, i1, i2]
    have nil (o : Nat) : ticksAt (wd c o) [] = [] := rfl
    by_cases h1 : lo + 2047 < kp k d ρ L r p
    · have e : gb2 k d ρ c L r lo p (y p) = .tick (wd c 128) (.alu (.add 32)) 1 (y p).1 :: if (y p).1 < 2048 then [.tick (wd c (148096 + 4 * (y p).1)) .exch p (y p).2.1] else [] := ite_eq_left h1
      have far {o : Nat} (ho : o < 148096) : ticksAt (wd c o) (if (y p).1 < 2048 then [Eff.tick (wd c (148096 + 4 * (y p).1)) .exch p (y p).2.1] else []) = [] := by
        split
        · rw [ticksAt_one, ite_eq_right (by omega), nil]; rfl
        · rfl
      rw [e, List.filter_cons_of_pos (by simp [h1]), List.filter_cons_of_neg (by simp; omega)]
      refine ⟨by rw [ticksAt_one, ite_eq_left rfl, far (by omega)]; rfl, by rw [ticksAt_one, ite_eq_right (by omega), far (by omega)]; rfl, fun t ht => ?_⟩
      rw [ticksAt_one, ite_eq_right (by omega), far (by omega), List.filter_cons_of_neg (by simp; omega)]; exact i3 t ht
    by_cases h2 : lo ≤ kp k d ρ L r p
    · have e : gb2 k d ρ c L r lo p (y p) = (.tick (wd c 256) (.alu (.add 32)) 1 (y p).1 :: if (y p).1 < 2048 then [.tick (wd c (156284 - 4 * (y p).1)) .exch p (y p).2.1] else []) ++ [.tick (wd c (528 + 4 * (kp k d ρ L r p - lo))) (.alu (.add 32)) 1 (y p).2.2] := by
        unfold gb2; rw [ite_eq_right h1, ite_eq_left h2]
      have far {o : Nat} (ho : o < 148096) : ticksAt (wd c o) (if (y p).1 < 2048 then [Eff.tick (wd c (156284 - 4 * (y p).1)) .exch p (y p).2.1] else []) = [] := by
        split
        · rw [ticksAt_one, ite_eq_right (by omega), nil]; rfl
        · rfl
      rw [e, List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_pos (by simp; omega)]
      have g {o : Nat} (ho : o < 148096) : ticksAt (wd c o) ((.tick (wd c 256) (.alu (.add 32)) 1 (y p).1 :: if (y p).1 < 2048 then [.tick (wd c (156284 - 4 * (y p).1)) .exch p (y p).2.1] else []) ++ [.tick (wd c (528 + 4 * (kp k d ρ L r p - lo))) (.alu (.add 32)) 1 (y p).2.2]) =
          (if 256 = o then [(.alu (.add 32), 1, (y p).1)] else []) ++ if 528 + 4 * (kp k d ρ L r p - lo) = o then [(.alu (.add 32), 1, (y p).2.2)] else [] := by
        rw [ticksAt_append, ticksAt_one, far ho, ticksAt_one, nil, List.append_nil, List.append_nil]
      refine ⟨by rw [g (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl, by rw [g (by omega), ite_eq_left rfl, ite_eq_right (by omega)]; rfl, fun t ht => ?_⟩
      rw [g (by omega), ite_eq_right (by omega), List.nil_append]
      obtain ⟨j1, j2⟩ := i3 t ht
      by_cases h3 : kp k d ρ L r p = lo + t
      · rw [ite_eq_left (by omega), List.filter_cons_of_pos (by simp [h3])]
        refine ⟨by simp [j1], fun z hz => ?_⟩
        simp only [List.nil_append, List.cons_append, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨rfl, rfl⟩
        · exact j2 z hz
      · rw [ite_eq_right (by omega), List.filter_cons_of_neg (by simp [h3])]; exact ⟨j1, j2⟩
    · have e : gb2 k d ρ c L r lo p (y p) = [] := by unfold gb2; rw [ite_eq_right h1, ite_eq_right h2]
      rw [e, List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simp; omega)]
      refine ⟨rfl, rfl, fun t ht => ?_⟩
      rw [List.filter_cons_of_neg (by simp; omega)]; exact i3 t ht

theorem kx32 (y : Nat) : kx y < 2 ^ 32 := by
  unfold kx; rw [a_gts, a_sel_ind, a_or, show AluOp.apply (.not 32) [y] = 2 ^ 32 - 1 - y % 2 ^ 32 from rfl]; split <;> omega

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat}
include h hρ

omit h hρ in
/-- The three places of a turn. -/
theorem bg_adr {w y x : Nat} (hw : w + 1280 + 2 ^ 24 ≤ 2 ^ 32) (hy : y % 2 ^ 32 ≤ 2047) (hx : x ≤ 2047) : dis 32 ((AluOp.add 32).apply [w + 1280, (AluOp.shl 32).apply [y, 2]]) 148096 = w + (1280 + (148096 + 4 * (y % 2 ^ 32))) ∧
    dis 32 ((AluOp.sub 32).apply [w + 1280, (AluOp.shl 32).apply [y, 2]]) 156284 = w + (1280 + (156284 - 4 * (y % 2 ^ 32))) ∧ dis 32 ((AluOp.add 32).apply [w + 1280, (AluOp.shl 32).apply [x, 2]]) 528 = w + (1280 + (528 + 4 * x)) := by
  have e : ∀ z, (AluOp.shl 32).apply [z, 2] = z * 4 % 2 ^ 32 := fun z => by rw [a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [e, a_add, Nat.mod_eq_of_lt (by omega)]; exact (disp (j := 148096) (by omega)).trans (by omega)
  · rw [e, a_sub]
    unfold ofInt dis
    have h1 : (y : Int) % 2 ^ 32 ≤ 2047 := by omega
    rw [show ((w + 1280 : Nat) : Int) - ((y * 4 % 2 ^ 32 : Nat) : Int) = ((w + 1280 : Nat) : Int) - 4 * ((y % 2 ^ 32 : Nat) : Int) by omega]
    unfold ofInt; omega
  · rw [e, a_add, Nat.mod_eq_of_lt (by omega)]; exact (disp (j := 528) (by omega)).trans (by omega)

/-- The exact count's turn at a score. -/
theorem Lw.bgE {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {L lo p n : Nat} {es : List Eff} {X : Tree} (hr : r < 8) (hlo : lo + 2047 < 2 ^ 32) (hp : p < 2 ^ 32) (h1 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ r) 128 x) (h2 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ r) 256 x)
    (hh : ∀ t < 2048, ∃ x < 2 ^ 32, Holds4 M (blk h hρ r) (528 + 4 * t) x) (hs : ∀ t < 2048, ∃ x < 2 ^ 32, Holds4 M (blk h hρ r) (148096 + 4 * t) x)
    (hX : ∀ y, Lw (eb h hρ r) M rd q Q n (es ++ gb2 k d ρ (blk h hρ r) L r lo p y) X) :
    Lw (eb h hρ r) M rd q Q (n + 3) es (TopK.bgE (win k (tb h hρ r q)) lo (lo + 2047) p (val k d ρ L (TopK.st L r + p)) X) := by
  have hw := win_r h hρ (q := q) hr
  have hv := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := TopK.st L r + p)
  have hK : k16 (val k d ρ L (TopK.st L r + p)) = kp k d ρ L r p := k16_eq hv
  have hKl : kp k d ρ L r p < 2 ^ 32 := ek_lt hv
  have hp' : p % 4294967296 = p := by omega
  unfold gb2 at hX
  unfold TopK.bgE
  rw [hK, a_leu]
  generalize kp k d ρ L r p = K at *
  refine Lw.br' (fun hc => ?_) fun hc => ?_
  · have hc : lo + 2047 < K := by have := ind_eq.1 hc; omega
    simp only [ite_eq_left hc] at hX
    unfold bgH
    refine Lw.atomR h hρ (n := n + 2) (o := 128) (by omega) (by omega) (by omega) h1 fun y hy => ?_
    beta_reduce
    rw [List.getD_cons_zero, a_gtu]
    refine Lw.br' (fun hc2 => ?_) fun hc2 => ?_
    · have hc2 : y ≤ 2047 := by have := ind_eq.1 hc2; omega
      rw [(bg_adr (w := win k (tb h hρ r q)) (y := y) (x := 0) (by omega) (by omega) (by omega)).1, Nat.mod_eq_of_lt hy]
      refine Lw.atomR h hρ (n := n) (o := 148096 + 4 * y) rfl (by omega) (by omega) (hs y (by omega)) (fun v hv => ?_) |>.mono (by omega)
      have := hX (y, v, 0)
      simpa [show y < 2048 by omega, hp'] using this
    · have hc2 : 2047 < y := by have := ind_ne.1 hc2; omega
      have := hX (y, 0, 0)
      exact (by simpa [show ¬y < 2048 by omega] using this : Lw _ _ _ _ _ n _ X).mono (by omega)
  · have hc : ¬lo + 2047 < K := by have := ind_ne.1 hc; omega
    simp only [ite_eq_right hc] at hX
    unfold bgL
    rw [a_ltu]
    refine Lw.br' (fun hc3 => ?_) fun hc3 => ?_
    · have hc3 : lo ≤ K := by have := ind_eq.1 hc3; omega
      simp only [ite_eq_left hc3] at hX
      have tbl {es' : List Eff} (hX' : ∀ z, Lw (eb h hρ r) M rd q Q n (es' ++ [.tick (wd (blk h hρ r) (528 + 4 * (K - lo))) (.alu (.add 32)) 1 z]) X) : Lw (eb h hρ r) M rd q Q (n + 1) es' (bgT (win k (tb h hρ r q)) lo (val k d ρ L (TopK.st L r + p)) X) := by
        unfold bgT
        rw [hK, show (AluOp.sub 32).apply [K, lo] = K - lo from sb_eq hc3 hKl, (bg_adr (w := win k (tb h hρ r q)) (y := 0) (x := K - lo) (by omega) (by omega) (by omega)).2.2]
        exact Lw.atomR h hρ (n := n) (o := 528 + 4 * (K - lo)) rfl (by omega) (by omega) (hh _ (by omega)) fun z _ => hX' z
      refine Lw.atomR h hρ (n := n + 2) (o := 256) (by omega) (by omega) (by omega) h2 fun y hy => ?_
      beta_reduce
      rw [List.getD_cons_zero, a_gtu]
      refine Lw.br' (fun hc2 => ?_) fun hc2 => ?_
      · have hc2 : y ≤ 2047 := by have := ind_eq.1 hc2; omega
        rw [(bg_adr (w := win k (tb h hρ r q)) (y := y) (x := 0) (by omega) (by omega) (by omega)).2.1, Nat.mod_eq_of_lt hy]
        have hs' := hs (2047 - y) (by omega)
        rw [show 148096 + 4 * (2047 - y) = 156284 - 4 * y by omega] at hs'
        refine Lw.atomR h hρ (n := n + 1) (o := 156284 - 4 * y) rfl (by omega) (by omega) hs' fun v hv => tbl fun z => ?_
        have := hX (y, v, z)
        simpa [show y < 2048 by omega, hp'] using this
      · have hc2 : 2047 < y := by have := ind_ne.1 hc2; omega
        refine Lw.mono (n := n + 1) (tbl (es' := es ++ [.tick (wd (blk h hρ r) 256) (.alu (.add 32)) (1 % 2 ^ 32) y]) fun z => ?_) (show n + 1 ≤ n + 2 by omega)
        have := hX (y, 0, z)
        simpa [show ¬y < 2048 by omega] using this
    · have hc3 : ¬lo ≤ K := by have := ind_ne.1 hc3; omega
      simp only [ite_eq_right hc3, List.append_nil] at hX
      exact (hX (0, 0, 0)).mono (by omega)

/-- And whatever is told. -/
theorem Free.bgE {M1 : Mem} {I1 R A : Loc → Prop} {lo pl u r' : Nat} {X : Tree} (hr : r < 8) (hlo : lo + 2047 < 2 ^ 32) (hA : ∀ o, (o = 128 ∨ o = 256 ∨ 528 ≤ o ∧ o < 8720 ∨ 148096 ≤ o ∧ o < 156288) → o % 4 = 0 → ∀ l ∈ wd (blk h hρ r) o, A l) (hX : Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' X) :
    Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' (TopK.bgE (win k (tb h hρ r q)) lo (lo + 2047) pl u X) := by
  have hw := win_r h hρ (q := q) hr
  have hKl : k16 u < 2 ^ 32 := kx32 _
  have at1 {o v : Nat} {op : AtomOp} {a : Nat} {K : List Nat → Tree} (ha : a = win k (tb h hρ r q) + (1280 + o)) (ho : o = 128 ∨ o = 256 ∨ 528 ≤ o ∧ o < 8720 ∨ 148096 ≤ o ∧ o < 156288) (h4 : o % 4 = 0) (hK : ∀ y, Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' (K y)) :
      Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' (.act (.atom op a v) K) := .inr (.inl ⟨atom_intoR h hρ (o := o) ha (by omega) h4 fun l hl => ⟨hA o ho h4 l hl, by simp⟩, fun _ _ => hK _⟩)
  unfold TopK.bgE
  generalize hK : k16 u = K at *
  refine Free.br' (fun hc => ?_) fun hc => Free.br' (fun hc3 => ?_) fun _ => hX
  · refine at1 (o := 128) (by omega) (.inl rfl) (by omega) fun y => Free.br' (fun hc2 => ?_) fun _ => hX
    have hc2 : y.getD 0 0 % 2 ^ 32 ≤ 2047 := by have := hc2; rw [a_gtu, ind_eq] at this; omega
    exact at1 (o := 148096 + 4 * (y.getD 0 0 % 2 ^ 32)) (bg_adr (x := 0) (by omega) hc2 (by omega)).1 (by omega) (by omega) fun _ => hX
  · have hc : K ≤ lo + 2047 := by rw [a_leu, ind_ne] at hc; omega
    have hc3 : lo ≤ K := by rw [a_ltu, ind_eq] at hc3; omega
    have tbl : Free (eb h hρ r q) M1 I1 R A [] (0 + 1024 * 0) r' (bgT (win k (tb h hρ r q)) lo u X) := by
      unfold bgT
      rw [hK, show (AluOp.sub 32).apply [K, lo] = K - lo from sb_eq hc3 hKl]
      exact at1 (o := 528 + 4 * (K - lo)) (bg_adr (y := 0) (by omega) (by omega) (by omega)).2.2 (by omega) (by omega) fun _ => hX
    refine at1 (o := 256) (by omega) (.inr (.inl rfl)) (by omega) fun y => Free.br' (fun hc2 => ?_) fun _ => tbl
    have hc2 : y.getD 0 0 % 2 ^ 32 ≤ 2047 := by have := hc2; rw [a_gtu, ind_eq] at this; omega
    exact at1 (o := 156284 - 4 * (y.getD 0 0 % 2 ^ 32)) (bg_adr (x := 0) (by omega) hc2 (by omega)).2.1 (by omega) (by omega) fun _ => tbl

attribute [local irreducible] TopK.bgE

omit h hρ in
theorem mem_ticksAt {fp : Fp} {l : List Eff} {z : AtomOp × Nat × Nat} : z ∈ ticksAt fp l ↔ .tick fp z.1 z.2.1 z.2.2 ∈ l := by
  unfold ticksAt
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, e⟩
    split at e
    · split at e
      · rename_i h; subst h; cases e; exact hx
      · cases e
    · cases e
  · exact fun h => ⟨_, h, by simp⟩

omit h hρ in
theorem chain_exch : ∀ {T : List (AtomOp × Nat × Nat)} {v z : Nat}, (∀ x ∈ T, x.1 = .exch ∧ x.2.1 < 2 ^ 32) → v < 2 ^ 32 → Chain v T z → z < 2 ^ 32 ∧ ∀ a, T ≠ [] → (∀ x ∈ T, x.2.1 = a) → z = a
  | [], v, z, _, hv, h => ⟨by rw [show z = v from h]; exact hv, fun _ h => absurd rfl h⟩
  | (op, a, x) :: T, v, z, hT, hv, ⟨_, h⟩ => by
    obtain ⟨rfl, ha⟩ : op = .exch ∧ a < 2 ^ 32 := hT _ (.head _)
    rw [show AtomOp.apply .exch v [a] = a from rfl, Nat.mod_eq_of_lt ha] at h
    obtain ⟨h1, h2⟩ := chain_exch (fun x hx => hT x (.tail _ hx)) ha h
    refine ⟨h1, fun a' _ hall => ?_⟩
    have e : a = a' := hall _ (.head _)
    by_cases hn : T = []
    · subst hn; exact (show z = a from h).trans e
    · exact h2 a' hn fun x hx => hall x (.tail _ hx)

omit h hρ in
/-- What a word holds that the phase only exchanges numbers into. -/
theorem slot_after {M M' : Mem} {es : Nat → List Eff} {fin : Fp → Nat} {c o v : Nat} (hf : Linear M es fin) (hs : ∀ l, ¬Wrote es l → M' l = M l)
    (htick : ∀ t < 1024, ∀ fp op a v, .tick fp op a v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (fin fp / 256 ^ i % 256)) (hk : ∀ q < 1024, ∀ x ∈ es q, ∃ o' op a v, x = .tick (wd c o') op a v ∧ o' % 4 = 0) (ho : o % 4 = 0) (hv : Holds4 M c o v) (hv2 : v < 2 ^ 32)
    (hx : ∀ q < 1024, ∀ op a v', .tick (wd c o) op a v' ∈ es q → op = .exch ∧ a < 2 ^ 32) :
    (∃ z < 2 ^ 32, Holds4 M' c o z) ∧ ∀ a0, (∀ q < 1024, ∀ op a v', .tick (wd c o) op a v' ∈ es q → a = a0) → (∃ q < 1024, ∃ op a v', .tick (wd c o) op a v' ∈ es q) → Holds4 M' c o a0 := by
  obtain ⟨T, hp, hc⟩ := hf (wd c o) v (by simp [wd]) (hv.word hv2)
  have hT {z : AtomOp × Nat × Nat} (hz : z ∈ T) : ∃ q < 1024, .tick (wd c o) z.1 z.2.1 z.2.2 ∈ es q := by
    obtain ⟨q, hq, h⟩ := List.mem_flatMap.1 (hp.subset hz); exact ⟨q, List.mem_range.1 hq, mem_ticksAt.1 h⟩
  obtain ⟨g1, g2⟩ := chain_exch (fun z hz => by obtain ⟨q, hq, h⟩ := hT hz; exact hx q hq _ _ _ h) hv2 hc
  have hw : (∃ q < 1024, ∃ op a v', .tick (wd c o) op a v' ∈ es q) → Holds4 M' c o (fin (wd c o)) ∧ T ≠ [] := by
    rintro ⟨q, hq, op, a, v', h⟩
    refine ⟨fun j hj => htick q hq _ _ _ _ h j _ (by simp [wd, hj]), fun e => ?_⟩
    have := hp.symm.subset (List.mem_flatMap.2 ⟨q, List.mem_range.2 hq, (mem_ticksAt (z := (op, a, v'))).2 h⟩)
    rw [e] at this; cases this
  constructor
  · by_cases he : ∃ q < 1024, ∃ op a v', .tick (wd c o) op a v' ∈ es q
    · exact ⟨_, g1, (hw he).1⟩
    · refine ⟨v, hv2, fun j hj => ?_⟩
      have hnw : ¬Wrote es (sr c (o + j)) := by
        rintro ⟨q, hq, x, hx', hl⟩
        obtain ⟨o', op, a, v', rfl, ho'⟩ := hk q hq x hx'
        obtain ⟨j', hj', e⟩ := wd_mem.1 hl
        have := sr_inj e
        obtain rfl : o' = o := by omega
        exact he ⟨q, hq, op, a, v', hx'⟩
      rw [hs _ hnw]; exact hv j hj
  · intro a0 hall he
    obtain ⟨h1, h2⟩ := hw he
    rwa [g2 a0 h2 fun z hz => by obtain ⟨q, hq, h⟩ := hT hz; exact hall q hq _ _ _ h] at h1

omit h hρ in
/-- The tickets that the threads get at a counter are the first numbers, each once. -/
theorem cover_tickets {n : Nat} {V : Nat → List Nat} (hV : Cover n V) {P : Nat → Prop} [DecidablePred P] {M : Mem} {es : Nat → List Eff} {fin : Fp → Nat} {c o : Nat} (hf : Linear M es fin) (hv : Holds4 M c o 0) (hn : n < 2 ^ 32) (Y : Nat → Nat → Nat)
    (hes : ∀ q < 1024, ticksAt (wd c o) (es q) = ((V q).filter fun p => P p).map fun p => (.alu (.add 32), 1, Y q p)) :
    (∀ q < 1024, ∀ p ∈ V q, P p → Y q p < num n P) ∧ (∀ q < 1024, ∀ p ∈ V q, P p → ∀ q' < 1024, ∀ p' ∈ V q', P p' → Y q p = Y q' p' → q = q' ∧ p = p') ∧ ∀ j < num n P, ∃ q < 1024, ∃ p ∈ V q, P p ∧ Y q p = j := by
  classical
  let S (q : Nat) : List Nat := if q < 1024 then (V q).filter fun p => P p else []
  have hS {q p : Nat} : p ∈ S q ↔ q < 1024 ∧ p ∈ V q ∧ P p := by
    simp only [S]; split
    · rw [List.mem_filter, decide_eq_true_eq]; exact ⟨fun h => ⟨‹_›, h⟩, fun h => h.2⟩
    · exact ⟨fun h => (by cases h), fun h => absurd h.1 ‹_›⟩
  have hSn (q : Nat) : (S q).Nodup := by
    simp only [S]; split
    · exact (hV.nodup q ‹_›).filter _
    · exact .nil
  let ℓ := (List.range 1024).flatMap fun q => (S q).map fun p => (q, p)
  have hℓ : ℓ.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun q _ => (hSn q).map fun a b h => (Prod.mk.inj h).2, ?_⟩
    refine List.nodup_range.imp fun {a b} hab p h1 h2 => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨j, -, h3⟩ := List.mem_map.1 h2
    exact hab (Prod.mk.inj h3).1.symm
  have hC (q p : Nat) : (q, p) ∈ ℓ.toFinset ↔ q < 1024 ∧ p ∈ S q := by
    rw [List.mem_toFinset]; simp [ℓ]
  have hcard : ℓ.toFinset.card = num n P := by
    rw [List.toFinset_card_of_nodup hℓ, List.length_flatMap, ← hV.num P]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    rw [List.length_map]; simp only [S]; rw [ite_eq_left (List.mem_range.1 hq)]
  obtain ⟨t1, t2, t3⟩ := tickets hf hv ℓ.toFinset Y S (fun q hq => by rw [hes q hq]; simp only [S]; rw [ite_eq_left hq]) hSn hC (by rw [hcard]; have := num_le n P; omega)
  rw [hcard] at t1 t3
  have mk {q p : Nat} (hq : q < 1024) (hp : p ∈ V q) (h : P p) : (q, p) ∈ ℓ.toFinset := (hC q p).2 ⟨hq, hS.2 ⟨hq, hp, h⟩⟩
  refine ⟨fun q hq p hp h => t1 _ (mk hq hp h), fun q hq p hp h q' hq' p' hp' h' e => Prod.mk.inj (t2 _ (mk hq hp h) _ (mk hq' hp' h') e), fun j hj => ?_⟩
  obtain ⟨⟨q, p⟩, hqp, e⟩ := t3 j hj
  obtain ⟨hq, hp⟩ := (hC q p).1 hqp
  obtain ⟨_, h1, h2⟩ := hS.1 hp
  exact ⟨q, hq, p, h1, h2, e⟩

/-- The words that the exact count has: its counters, the table, the slots of its lists. -/
def Co2 (o : Nat) : Prop := o % 4 = 0 ∧ (o = 128 ∨ o = 256 ∨ 528 ≤ o ∧ o < 8720 ∨ 148096 ≤ o ∧ o < 156288)
/-- What the exact count leaves: how many of the block's scores have a greater key than the range's, how many one of the range, the range's table, and, where both lists have room, the lists: from the front the former's places, from the back the latter's, each once. -/
structure Ex2 (c n : Nat) (K : Nat → Nat) (lo : Nat) (M : Mem) : Prop where
  a : Holds4 M c 128 (num n fun p => lo + 2047 < K p)
  e : Holds4 M c 256 (num n fun p => lo ≤ K p ∧ K p ≤ lo + 2047)
  slot : ∀ y < 2048, ∃ v < 2 ^ 32, Holds4 M c (148096 + 4 * y) v
  front : ((num n fun p => lo + 2047 < K p) + num n fun p => lo ≤ K p ∧ K p ≤ lo + 2047) ≤ 2048 → ∃ f : Nat → Nat, (∀ y < num n fun p => lo + 2047 < K p, f y < n ∧ lo + 2047 < K (f y) ∧ Holds4 M c (148096 + 4 * y) (f y)) ∧
    ∀ y < num n fun p => lo + 2047 < K p, ∀ y' < num n fun p => lo + 2047 < K p, f y = f y' → y = y'
  back : ((num n fun p => lo + 2047 < K p) + num n fun p => lo ≤ K p ∧ K p ≤ lo + 2047) ≤ 2048 → ∃ f : Nat → Nat, (∀ y < num n fun p => lo ≤ K p ∧ K p ≤ lo + 2047, f y < n ∧ (lo ≤ K (f y) ∧ K (f y) ≤ lo + 2047) ∧ Holds4 M c (156284 - 4 * y) (f y)) ∧
    ∀ y < num n fun p => lo ≤ K p ∧ K p ≤ lo + 2047, ∀ y' < num n fun p => lo ≤ K p ∧ K p ≤ lo + 2047, f y = f y' → y = y'

/-- What stays when a phase writes only such words. -/
theorem S3.co2 {L : Nat} {M M' : Mem} (hn : ln L r ≤ 65536) (hM : S3 k d h hρ L r M) (hp : ∀ o, Co2 o → ∀ l ∈ wd (blk h hρ r) o, (M' l).plain) (hs : ∀ l, (∀ o, Co2 o → l ∉ wd (blk h hρ r) o) → M' l = M l) : S3 k d h hρ L r M' := by
  have key {l : Loc} (h1 : ∀ i, (32 ≤ i ∧ i < 17024 ∨ 148096 ≤ i) → l ≠ sr (blk h hρ r) i) : M' l = M l := hs l fun o ho hl => by
    obtain ⟨j, hj, e⟩ := wd_mem.1 hl; obtain ⟨h2, h3⟩ := ho; exact h1 _ (by omega) e
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun p hp' j hj => ?_⟩
  · rw [key fun i h1 e => ?_]; exact hM.given l hl
    subst e; exact x3_given h hρ (r := r) (d := d) (.inl ⟨i, by omega, rfl⟩) hl
  · by_cases ht : ∃ o, Co2 o ∧ l ∈ wd (blk h hρ r) o
    · obtain ⟨o, ho, hl⟩ := ht; exact hp o ho l hl
    · rw [hs l fun o h1 h2 => ht ⟨o, h1, h2⟩]; exact hM.plain l hl
  · rw [key fun i h1 e => by have := sr_inj e; omega]; exact hM.score p hp' j hj

omit h hρ in
/-- The exact count's rounds. -/
def bgl (t : Thread k) (F m0 : Nat) (c : RsP) (p rm lo m g : Nat) : Tree := rsD t c 1 p rm (T12991 (t := t) F (T12956 (t := t) F m0) m) lo (lo + 2047) g c.nl
omit h hρ in
theorem bgl_zero {t : Thread k} {F m0 p rm lo g : Nat} {c : RsP} : bgl t F m0 c p rm lo 0 g = .more := by unfold bgl rsD; rfl
set_option maxRecDepth 100000 in
theorem bgl_eq {F m0 L p rm lo m i : Nat} {c : RsP} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hcn : c.n = ln L r) (hg : c.g = sg L r) (hi : i < sg L r) :
    bgl (tb h hρ r q) F m0 c p rm lo (m + 1) i = .tau (TopK.vT (fun j => TopK.bgE (win k (tb h hρ r q)) lo (lo + 2047) (16384 * i + q + 1024 * j)) (fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) q (min (ln L r - 16384 * i) 16384)
      (if i + 1 = sg L r then rsD (tb h hρ r q) c 1 p rm (T13546 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m0)) lo c.nl else bgl (tb h hρ r q) F m0 c p rm lo m (i + 1)) 16 0) := by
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
  have e5 : (AluOp.add 32).apply [v2 k (tb h hρ r q), (AluOp.shl 32).apply [i, 14]] = 16384 * i + q := by rw [h2, a_shl, show Nat.min (14 % 2 ^ 32) 32 = 14 from rfl, a_add]; omega
  have key : bgl (tb h hρ r q) F m0 c p rm lo (m + 1) i = _ := T12991_eq (t := tb h hρ r q) (F := F) (m := m) (rc := T12956 (t := tb h hρ r q) F m0) (lo := lo) (hi := lo + 2047) (g := i) (y0 := win k (tb h hρ r q) + 1280 + 32768 * i + 2 * q) (pl := 16384 * i + q) h2 hq (by rw [e1]; omega) (by omega) e2 e5 (by omega)
  rw [key, e1]
  refine congrArg Tree.tau ?_
  rw [show (fun j => win k (tb h hρ r q) + 1280 + 32768 * i + 2 * q + 17024 + 2048 * j) = fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j from funext fun j => by omega]
  congr 1
  refine (T13543_eq F m0 m 1 p rm lo (lo + 2047) i).trans ?_
  have e4 : AluOp.apply (.add 32) [i, 1] = i + 1 := by rw [a_add]; omega
  rw [hg, e4, a_ne, show ind (¬(i + 1) % 2 ^ 32 = sg L r % 2 ^ 32) = ind (¬i + 1 = sg L r) from ind_iff (by omega)]
  split
  · rename_i hc; exact br_not (not_not.2 hc) _ _
  · rename_i hc; exact br_yes hc _ _

/-- The exact count's loop, whatever is told. -/
theorem Free.bgl {F m0 L p rm lo : Nat} {c : RsP} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hcn : c.n = ln L r) (hg : c.g = sg L r) (hlo : lo + 2047 < 2 ^ 32) :
    Free (eb h hρ r q) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ o, Co2 o ∧ l ∈ wd (blk h hρ r) o) [] (0 + 1024 * 0) 0 (TopK.bgl (tb h hρ r q) F m0 c p rm lo F 0) := by
  have hE : ∀ i j u r' X, Free (eb h hρ r q) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ o, Co2 o ∧ l ∈ wd (blk h hρ r) o) [] (0 + 1024 * 0) r' X → Free (eb h hρ r q) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ o, Co2 o ∧ l ∈ wd (blk h hρ r) o) [] (0 + 1024 * 0) (r' + 0) ((fun i j => TopK.bgE (win k (tb h hρ r q)) lo (lo + 2047) (16384 * i + q + 1024 * j)) i j u X) :=
    fun i j u r' X hX => by
      have hA : ∀ o, (o = 128 ∨ o = 256 ∨ 528 ≤ o ∧ o < 8720 ∨ 148096 ≤ o ∧ o < 156288) → o % 4 = 0 → ∀ l ∈ wd (blk h hρ r) o, (fun l => ∃ o, Co2 o ∧ l ∈ wd (blk h hρ r) o) l := fun o ho h5 l hl => Exists.intro o ⟨And.intro h5 ho, hl⟩
      have := Free.bgE h hρ (r := r) (q := q) (lo := lo) (pl := 16384 * i + q + 1024 * j) (u := u) hr hlo hA hX
      exact this
  have hZ : Free (eb h hρ r q) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ o, Co2 o ∧ l ∈ wd (blk h hρ r) o) [] (0 + 1024 * 0) 0 (rsD (tb h hρ r q) c 1 p rm (T13546 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m0)) lo c.nl) := by
    obtain ⟨K, e⟩ := T13546_bar (t := tb h hρ r q) (c := c) (F := F) (m := m0) (i := 1) (p := p) (rm := rm) (lo := lo); rw [e]; exact Free.bar
  have hlp : ∀ m, ∀ i < sg L r, TopK.bgl (tb h hρ r q) F m0 c p rm lo (m + 1) i = _ := fun m i hi => bgl_eq h hρ (m := m) hr hq hL2 hcn hg hi
  have := Free.vloop h hρ (r := r) (q := q) (L := L) (c1 := 0) (r0 := 0) hlp (fun _ => bgl_zero) hE hZ F 0 (sg_pos hr hL2.1).1
  exact this.up (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **RESCAN1's exact count.** -/
theorem cnt2 {F m0 L x rm B n b : Nat} {cf : Nat → RsP} {b0 : Nat} {rd O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} (hF : 5 ≤ F) (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hc : ∀ q < 1024, (cf q).n = ln L r ∧ (cf q).g = sg L r ∧ (cf q).bz = bs b0) (hlo : bs b0 + 2048 * x + 2047 < 2 ^ 32)
    (hM : S3 k d h hρ L r M) (hpl : ∀ l, O l → (M l).plain) (hO : ∀ o, Co2 o → ∀ l ∈ wd (blk h hρ r) o, O l ∧ rd l) (hrd : ∀ l, Ixs k d h hρ L r l → rd l) (h1 : Holds4 M (blk h hρ r) 128 0) (h2 : Holds4 M (blk h hρ r) 256 0) (h0 : ∀ t < 2048, Holds4 M (blk h hρ r) (528 + 4 * t) 0) (hsl : ∀ y < 2048, ∃ v < 2 ^ 32, Holds4 M (blk h hρ r) (148096 + 4 * y) v)
    (hT : ∀ q < 1024, Ts q = (rsD (tb h hρ r q) (cf q) 1 (2048 * x) rm (T12985 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m0)) (cf q).nl).next [])
    (next : ∀ M' Ts, S3 k d h hρ L r M' → (∀ l, O l → (M' l).plain) → (∀ l, (∀ o, Co2 o → l ∉ wd (blk h hρ r) o) → M' l = M l) → Ex2 (blk h hρ r) (ln L r) (kp k d ρ L r) (bs b0 + 2048 * x) M' → (∀ t < 2048, Holds4 M' (blk h hρ r) (528 + 4 * t) (num (ln L r) fun p => kp k d ρ L r p = bs b0 + 2048 * x + t)) →
      (∀ q < 1024, Ts q = (rsD (tb h hρ r q) (cf q) 1 (2048 * x) rm (T13546 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m0)) (bs b0 + 2048 * x) (cf q).nl).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 270) Fin n (b + 1) M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 270) Fin (n + 1) b M Ts := by
  have h4 := sg_le (r := r) hL2.2
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have hpos := (sg_pos hr hL2.1).1
  generalize hlo' : bs b0 + 2048 * x = lo at *
  let Te (q : Nat) : Tree := rsD (tb h hρ r q) (cf q) 1 (2048 * x) rm (T13546 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m0)) lo (cf q).nl
  have hV := vz_cover (s := sg L r) (n := ln L r) (by omega)
  have hTe {q : Nat} : (Te q).rests ∧ (Te q).halts := by obtain ⟨K, e⟩ := T13546_bar (t := tb h hρ r q) (c := cf q) (F := F) (m := m0) (i := 1) (p := 2048 * x) (rm := rm) (lo := lo); simp only [Te]; rw [e]; exact ⟨rfl, rfl⟩
  have hTf {q : Nat} {R A : Loc → Prop} : Free (eb h hρ r q) (mem0 k d) (Given k) R A [] (0 + 1024 * 0) 0 (Te q) := by obtain ⟨K, e⟩ := T13546_bar (t := tb h hρ r q) (c := cf q) (F := F) (m := m0) (i := 1) (p := 2048 * x) (rm := rm) (lo := lo); simp only [Te]; rw [e]; exact Free.bar
  have hT' (q : Nat) (hq : q < 1024) : Ts q = bgl (tb h hρ r q) F m0 (cf q) (2048 * x) rm lo F 0 := by
    obtain ⟨_, c1, c2⟩ := hc q hq
    rw [hT q hq, T12985_next, c1, c2]
    have e1 : AluOp.apply (.add 32) [2048 * x, bs b0] = lo := by rw [a_add]; omega
    have e2 : AluOp.apply (.add 32) [lo, 2047] = lo + 2047 := by rw [a_add]; omega
    rw [e1, e2, br_zero (by rw [a_eq, ind_eq]; omega)]
    unfold bgl; rfl
  have hlp (q : Nat) (hq : q < 1024) (m i : Nat) (hi : i < sg L r) := bgl_eq h hρ (c := cf q) (F := F) (m0 := m0) (p := 2048 * x) (rm := rm) (lo := lo) (m := m) hr hq hL2 (hc q hq).1 (hc q hq).2.1 hi
  have hixo {l : Loc} (hl : Ixs k d h hρ L r l) {o : Nat} (ho : Co2 o) : l ∉ wd (blk h hρ r) o := fun hl' => by
    obtain ⟨p, hp, j, hj, rfl⟩ := hl; obtain ⟨_, _, e⟩ := wd_mem.1 hl'; have := sr_inj e; obtain ⟨h5, h6⟩ := ho; omega
  let P (q : Nat) (es : List Eff) (T : Tree) : Prop := (q < 1024 ∧ VsG (gb2 k d ρ (blk h hρ r) L r lo) (vz (sg L r) (ln L r) q) es) ∧ T = Te q
  have hk {q : Nat} {es : List Eff} {T : Tree} (hP : P q es T) {x : Eff} (hx : x ∈ es) : ∃ o op a v, x = .tick (wd (blk h hρ r) o) op a v ∧ Co2 o ∧ (148096 ≤ o → op = .exch ∧ a < 2 ^ 32) := by
    obtain ⟨⟨hq, y, rfl⟩, _⟩ := hP
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    have hpn := hV.lt hq hp
    obtain ⟨o, op, a, v, e, h5, h6⟩ := gb2_mem hx
    refine ⟨o, op, a, v, e, ⟨h5, by omega⟩, fun h7 => ?_⟩
    rcases h6 with h6 | h6 | h6 | ⟨_, _, h8, h9⟩
    · omega
    · omega
    · omega
    · exact ⟨h8, by omega⟩
  refine Cta.phaseX (B := B + 270) (R := fun _ _ => False) (A := fun l => ∃ o, Co2 o ∧ l ∈ wd (blk h hρ r) o) (x := []) (v0 := 0) (r0 := 0) (bd := fun _ _ => True) (cp := fun _ T => T) P hpl (fun _ _ h => by cases h) (.inl rfl) (fun l hl => by
    obtain ⟨o, ho, hl⟩ := hl.resolve_right (by simp); exact ⟨(hO o ho l hl).2, (fun h => by cases h), fun _ _ => id⟩) (.inl ⟨rfl, rfl⟩) (fun q hq => ?_) (fun _ _ => .id) (.inl fun _ _ => trivial) (fun w hw => ?_) (fun q hq es T hP x hx => ?_) (fun es fin Ts' hP hf' => ?_) fun es fin Ts' M' hP hf' hpl' hs hO' hput htick => ?_
  · rw [hT' q hq]
    exact Free.bgl h hρ hr hq hL2 (hc q hq).1 (hc q hq).2.1 hlo
  · refine Ww.lanes (P := P) (n := B + 269) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact hTe.2
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    beta_reduce
    rw [hT' q' hq1]
    have := Lw.vloopG h hρ (β := Nat × Nat × Nat) (M := M) (rd := fun t l => rd l ∧ (false = true → b ≤ 1 → ¬D l) ∧ ¬(∃ o, Co2 o ∧ l ∈ wd (blk h hρ r) o) ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬False) (Q := P q') (lp := bgl (tb h hρ r q') F m0 (cf q') (2048 * x) rm lo)
      (E := fun i j => TopK.bgE (win k (tb h hρ r q')) lo (lo + 2047) (16384 * i + q' + 1024 * j)) (g := gb2 k d ρ (blk h hρ r) L r lo) (Pd := fun es => ∀ x ∈ es, ∀ l ∈ x.locs, ¬Ixs k d h hρ L r l) (c0 := 3) (n0 := 0) hq1 hL2 (fun m i hi => hlp q' hq1 m i hi) hM (fun es p x _ hP y hy => (List.mem_append.1 hy).elim (hP y) fun hy l hl hl' => ?_)
      (fun l hl => ⟨⟨hrd l hl, (fun h => by cases h), fun ⟨o, ho, hl'⟩ => hixo hl ho hl', by simp, fun _ _ _ => id⟩, fun es hP x hx hl' => hP x hx l hl' hl⟩) (fun i hi j hj hlt n' es X _ hX => ?_) (fun es _ hs => .stop ⟨⟨hq1, hs⟩, rfl⟩ hTe.1) (sg L r - 1) 0 [] [] F (by omega) (by omega) (by simp) VsG.nil rfl
    · exact this.mono (by omega)
    · obtain ⟨o, op, a, v, rfl, h5, h6⟩ := gb2_mem hy
      exact hixo hl' ⟨h5, by omega⟩ hl
    · beta_reduce
      rw [show 16384 * i + q' + 1024 * j = 16384 * i + 1024 * j + q' by omega]
      exact Lw.bgE h hρ hr (by omega) (by omega) ⟨0, by decide, h1⟩ ⟨0, by decide, h2⟩ (fun t ht => ⟨0, by decide, h0 t ht⟩) hsl hX
  · obtain ⟨o, op, a, v, rfl, ho, _⟩ := hk hP hx; exact ⟨wd_nodup, fun l hl => (hO o ho l hl).1⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      obtain ⟨o, _, _, _, rfl, ho, _⟩ := hk (hP q hq) hx; obtain ⟨o', _, _, _, rfl, ho', _⟩ := hk (hP q' hq') hy
      have := ho.1; have := ho'.1
      by_cases e : o = o'
      · rw [e]; exact .inl rfl
      · exact .inr (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  -- what is left
  have hY : ∀ q, ∃ y : Nat → Nat × Nat × Nat, q < 1024 → es q = (vz (sg L r) (ln L r) q).flatMap fun p => gb2 k d ρ (blk h hρ r) L r lo p (y p) := fun q => by
    by_cases hq : q < 1024
    · obtain ⟨y, e⟩ := (hP q hq).1.2; exact ⟨y, fun _ => e⟩
    · exact ⟨fun _ => default, fun h => absurd h hq⟩
  choose Y hY using hY
  have sep {o : Nat} (ho : o % 4 = 0) : ∀ q < 1024, ∀ x ∈ es q, (∃ op a v, x = .tick (wd (blk h hρ r) o) op a v) ∨ ∀ l ∈ wd (blk h hρ r) o, l ∉ x.locs := fun q hq x hx => by
    obtain ⟨o', op, a, v, rfl, ho', _⟩ := hk (hP q hq) hx
    have := ho'.1
    by_cases e : o' = o
    · subst e; exact .inl ⟨_, _, _, rfl⟩
    · exact .inr fun l hl => wd_disj (by omega) l hl
  have cnt {o : Nat} (P' : Nat → Prop) [DecidablePred P'] (ho : o % 4 = 0) (hv : Holds4 M (blk h hρ r) o 0) (hl : ∀ q < 1024, (ticksAt (wd (blk h hρ r) o) (es q)).length = ((vz (sg L r) (ln L r) q).filter fun p => P' p).length ∧ ∀ z ∈ ticksAt (wd (blk h hρ r) o) (es q), z.1 = .alu (.add 32) ∧ z.2.1 = 1) : Holds4 M' (blk h hρ r) o (num (ln L r) P') := by
    have := settled_ones (M' := M') (n := fun q => ((vz (sg L r) (ln L r) q).filter fun p => P' p).length) hf' hv hl (by rw [hV.num]; have := num_le (ln L r) P'; omega) (sep ho) hs htick
    rwa [hV.num, Nat.zero_add] at this
  have tk1 (q : Nat) (hq : q < 1024) := ticks_gb (k := k) (d := d) (ρ := ρ) (c := blk h hρ r) (L := L) (r := r) (lo := lo) (y := Y q) (l := vz (sg L r) (ln L r) q)
  have ones {l : List Nat} {f : Nat → Nat} : (l.map fun p => ((.alu (.add 32), 1, f p) : AtomOp × Nat × Nat)).length = l.length ∧ ∀ z ∈ l.map (fun p => ((.alu (.add 32), 1, f p) : AtomOp × Nat × Nat)), z.1 = .alu (.add 32) ∧ z.2.1 = 1 :=
    ⟨List.length_map _, fun z hz => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hz; exact ⟨rfl, rfl⟩⟩
  obtain ⟨a1, a2, a3⟩ := cover_tickets hV (P := fun p => lo + 2047 < kp k d ρ L r p) hf' h1 (by omega) (fun q p => (Y q p).1) fun q hq => by rw [hY q hq]; exact (tk1 q hq).1
  obtain ⟨b1, b2, b3⟩ := cover_tickets hV (P := fun p => lo ≤ kp k d ρ L r p ∧ kp k d ρ L r p ≤ lo + 2047) hf' h2 (by omega) (fun q p => (Y q p).1) fun q hq => by rw [hY q hq]; exact (tk1 q hq).2.1
  have sl (y : Nat) (hy : y < 2048) := slot_after (o := 148096 + 4 * y) hf' hs htick (fun q hq x hx => by obtain ⟨o, op, a, v, e, ho, _⟩ := hk (hP q hq) hx; exact ⟨o, op, a, v, e, ho.1⟩) (by omega) (hsl y hy).choose_spec.2 (hsl y hy).choose_spec.1
    (fun q hq op a v' hx => by
      obtain ⟨o, op', a', v'', e, ho, h7⟩ := hk (hP q hq) hx
      simp only [Eff.tick.injEq] at e; obtain ⟨e1, rfl, rfl, rfl⟩ := e
      have := wd_inj e1; exact h7 (by omega))
  -- whose place a slot takes
  have who {q a v' o : Nat} {opx : AtomOp} (hq : q < 1024) (ho : 148096 ≤ o) (hx : .tick (wd (blk h hρ r) o) opx a v' ∈ es q) : a ∈ vz (sg L r) (ln L r) q ∧ (lo + 2047 < kp k d ρ L r a ∧ o = 148096 + 4 * (Y q a).1 ∨ (lo ≤ kp k d ρ L r a ∧ kp k d ρ L r a ≤ lo + 2047) ∧ (Y q a).1 < 2048 ∧ o = 156284 - 4 * (Y q a).1) := by
    rw [hY q hq] at hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    unfold gb2 at hx
    split at hx
    · rcases List.mem_cons.1 hx with e | hx
      · simp only [Eff.tick.injEq] at e; have := wd_inj e.1; omega
      · split at hx
        · have e := List.mem_singleton.1 hx
          simp only [Eff.tick.injEq] at e; obtain ⟨e1, -, rfl, -⟩ := e
          exact ⟨hp, .inl ⟨‹_›, wd_inj e1⟩⟩
        · cases hx
    · split at hx
      · rcases List.mem_append.1 hx with hx | hx
        · rcases List.mem_cons.1 hx with e | hx
          · simp only [Eff.tick.injEq] at e; have := wd_inj e.1; omega
          · split at hx
            · have e := List.mem_singleton.1 hx
              simp only [Eff.tick.injEq] at e; obtain ⟨e1, -, rfl, -⟩ := e
              exact ⟨hp, .inr ⟨⟨‹_›, by omega⟩, ‹_›, wd_inj e1⟩⟩
            · cases hx
        · have e := List.mem_singleton.1 hx
          simp only [Eff.tick.injEq] at e; have := wd_inj e.1; omega
      · cases hx
  have qof {q p : Nat} (hq : q < 1024) (hp : p ∈ vz (sg L r) (ln L r) q) : q = p % 1024 := by obtain ⟨_, _, _, _, _, e⟩ := vz_mem.1 hp; omega
  refine .inr ⟨⟨6752, fun q hq => by rw [(hP q hq).2]; exact T13546_bar⟩, fun Ts'' hT'' => next M' Ts'' (hM.co2 h hρ hn (fun o ho l hl => hpl' l (hO o ho l hl).1) fun l hl => ?_) hpl' (fun l hl => ?_) ⟨?_, ?_, fun y hy => (sl y hy).1, fun hAE => ?_, fun hAE => ?_⟩ (fun t ht => ?_) fun q hq => by rw [hT'' q hq, (hP q hq).2]⟩
  · refine hs l ?_
    rintro ⟨q, hq, x, hx, hl'⟩
    obtain ⟨o, op, a, v, rfl, ho, _⟩ := hk (hP q hq) hx; exact hl o ho hl'
  · refine hs l ?_
    rintro ⟨q, hq, x, hx, hl'⟩
    obtain ⟨o, op, a, v, rfl, ho, _⟩ := hk (hP q hq) hx; exact hl o ho hl'
  · exact cnt _ (by omega) h1 fun q hq => by rw [hY q hq, (tk1 q hq).1]; exact ones
  · exact cnt _ (by omega) h2 fun q hq => by rw [hY q hq, (tk1 q hq).2.1]; exact ones
  · have key : ∀ y, ∃ p, y < (num (ln L r) fun p => lo + 2047 < kp k d ρ L r p) → (p < ln L r ∧ lo + 2047 < kp k d ρ L r p ∧ Holds4 M' (blk h hρ r) (148096 + 4 * y) p) ∧ (Y (p % 1024) p).1 = y := fun y => by
      by_cases hy : y < num (ln L r) fun p => lo + 2047 < kp k d ρ L r p
      swap
      · exact ⟨0, fun h => absurd h hy⟩
      obtain ⟨q, hq, p, hp, h5, h6⟩ := a3 y hy
      refine ⟨p, fun _ => ⟨⟨hV.lt hq hp, h5, (sl y (by omega)).2 p (fun q' hq' op a v' hx => ?_) ⟨q, hq, .exch, p, (Y q p).2.1, ?_⟩⟩, by rw [← qof hq hp]; exact h6⟩⟩
      · obtain ⟨w1, ⟨w2, w3⟩ | ⟨w2, w3, w4⟩⟩ := who hq' (by omega) hx
        · exact (a2 _ hq' _ w1 w2 _ hq _ hp h5 (by omega)).2
        · have := b1 _ hq' _ w1 w2; omega
      · rw [hY q hq]
        refine List.mem_flatMap.2 ⟨p, hp, ?_⟩
        unfold gb2
        rw [ite_eq_left h5, ite_eq_left (by omega), h6]; simp
    choose f hf using key
    exact ⟨f, fun y hy => (hf y hy).1, fun y hy y' hy' e => by have e1 := (hf y hy).2; have e2 := (hf y' hy').2; rw [e] at e1; exact e1.symm.trans e2⟩
  · have key : ∀ y, ∃ p, y < (num (ln L r) fun p => lo ≤ kp k d ρ L r p ∧ kp k d ρ L r p ≤ lo + 2047) → (p < ln L r ∧ (lo ≤ kp k d ρ L r p ∧ kp k d ρ L r p ≤ lo + 2047) ∧ Holds4 M' (blk h hρ r) (156284 - 4 * y) p) ∧ (Y (p % 1024) p).1 = y := fun y => by
      by_cases hy : y < num (ln L r) fun p => lo ≤ kp k d ρ L r p ∧ kp k d ρ L r p ≤ lo + 2047
      swap
      · exact ⟨0, fun h => absurd h hy⟩
      obtain ⟨q, hq, p, hp, h5, h6⟩ := b3 y hy
      have hsl' := (sl (2047 - y) (by omega)).2 p
      rw [show 148096 + 4 * (2047 - y) = 156284 - 4 * y by omega] at hsl'
      refine ⟨p, fun _ => ⟨⟨hV.lt hq hp, h5, hsl' (fun q' hq' op a v' hx => ?_) ⟨q, hq, .exch, p, (Y q p).2.1, ?_⟩⟩, by rw [← qof hq hp]; exact h6⟩⟩
      · obtain ⟨w1, ⟨w2, w3⟩ | ⟨w2, w3, w4⟩⟩ := who hq' (by omega) hx
        · have := a1 _ hq' _ w1 w2; omega
        · exact (b2 _ hq' _ w1 w2 _ hq _ hp h5 (by omega)).2
      · rw [hY q hq]
        refine List.mem_flatMap.2 ⟨p, hp, ?_⟩
        unfold gb2
        rw [ite_eq_right (by omega), ite_eq_left h5.1, ite_eq_left (by omega), h6]; simp
    choose f hf using key
    exact ⟨f, fun y hy => (hf y hy).1, fun y hy y' hy' e => by have e1 := (hf y hy).2; have e2 := (hf y' hy').2; rw [e] at e1; exact e1.symm.trans e2⟩
  · exact cnt _ (by omega) (h0 t ht) fun q hq => by rw [hY q hq]; exact (tk1 q hq).2.2 t ht

/-- **The exact count's counters are cleared.** -/
theorem ctr2 {F m0 x rm B n b : Nat} {cf : Nat → RsP} {rd O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} (hr : r < 8) (hc : ∀ q < 1024, (cf q).pb = 1 ∧ big1 (cf q) 1 = 0) (hpl : ∀ l, O l → (M l).plain) (hO : ∀ l, l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 → O l)
    (hT : ∀ q < 1024, Ts q = rsA (tb h hρ r q) (cf q) 1 (2048 * x) rm 0 0 (T12969 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m0)) (nz1 1) (cl1 1 1) (cf q).nl)
    (next : ∀ M' Ts, (∀ l, O l → (M' l).plain) → (∀ l, l ∉ wd (blk h hρ r) 128 → l ∉ wd (blk h hρ r) 256 → M' l = M l) → Holds4 M' (blk h hρ r) 128 0 → Holds4 M' (blk h hρ r) 256 0 →
      (∀ q < 1024, Ts q = (rsD (tb h hρ r q) (cf q) 1 (2048 * x) rm (T12985 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m0)) (cf q).nl).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 4) Fin n (b + 1) M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 4) Fin (n + 1) b M Ts := by
  let Te (q : Nat) : Tree := rsD (tb h hρ r q) (cf q) 1 (2048 * x) rm (T12985 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m0)) (cf q).nl
  let lg (q : Nat) : List Eff := if q = 0 then [.put (wd (blk h hρ r) 128) 0, .put (wd (blk h hρ r) 256) 0] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q = 0 ∧ (e = .put (wd (blk h hρ r) 128) 0 ∨ e = .put (wd (blk h hρ r) 256) 0) := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, by simpa using he⟩
    · cases he
  have hTe {q : Nat} : ∃ K, Te q = .act (.bar 6192) K := T12985_bar
  have hw (q : Nat) := win_r h hρ (q := q) hr
  have hT' (q : Nat) (hq : q < 1024) : Ts q = br (ind (¬q = 0)) (.act (.st (.sp .shared) 4 (win k (tb h hρ r q) + 1408) [0]) fun _ => .act (.st (.sp .shared) 4 (win k (tb h hρ r q) + 1536) [0]) fun _ => Te q) (Te q) := by
    rw [hT q hq, T12969_pb F m0 1 _ rm 0 0 _ (hc q hq).1, br_zero (hc q hq).2]
    unfold bigT
    rw [v52, show v2 k (tb h hρ r q) = q from th_val h hq, a_ne, show ind (¬q % 2 ^ 32 = 0 % 2 ^ 32) = ind (¬q = 0) from ind_iff (by omega)]
  refine Cta.phase (B := B + 4) (R := fun q l => q = 0 ∧ (l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256)) (A := fun _ => False) (fun q es T => es = lg q ∧ T = Te q) hpl (fun _ _ h => by cases h) (fun _ h => h.elim) (fun q hq => ?_) (fun w hw' => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hpl' hs hO' hput htick => ?_
  · rw [hT' q hq]
    have hTf : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => q = 0 ∧ (l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256)) (fun _ => False) [] (0 + 1024 * 0) 0 (Te q) := by obtain ⟨K, e⟩ := hTe (q := q); rw [e]; exact Free.bar
    refine Free.br' (fun hc => ?_) fun _ => hTf
    have h0 := not_not.1 (ind_eq.1 hc)
    refine .inr (.inl ⟨st_intoR h hρ (vs := [0]) (o := 128) (by omega) (by decide) (.inl rfl) (by decide) fun i hi l hl => ⟨h0, .inl ?_⟩, fun _ _ => .inr (.inl ⟨st_intoR h hρ (vs := [0]) (o := 256) (by omega) (by decide) (.inl rfl) (by decide) fun i hi l hl => ⟨h0, .inr ?_⟩, fun _ _ => hTf⟩)⟩)
    · obtain rfl : i = 0 := by simpa using hi
      exact hl
    · obtain rfl : i = 0 := by simpa using hi
      exact hl
  · refine Ww.lanes (P := fun q es T => es = lg q ∧ T = Te q) (n := B + 3) (fun q hq => ?_) fun q es T hT => by obtain ⟨K, e⟩ := hTe (q := q); rw [hT.2, e]; exact rfl
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    beta_reduce
    rw [hT' q' hq1]
    have hTr : (Te q').rests := by obtain ⟨K, e⟩ := hTe (q := q'); rw [e]; exact rfl
    refine Lw.br' (fun hc => ?_) fun hc => .stop ⟨by simp only [lg]; rw [ite_eq_right (ind_ne.1 hc)], rfl⟩ hTr
    have h0 := not_not.1 (ind_eq.1 hc)
    have := hw q'
    refine Lw.stR h hρ (n := B + 2) (vs := [0]) (o := 128) (by omega) (by decide) (.inl rfl) (by decide) (Lw.stR h hρ (n := B + 1) (vs := [0]) (o := 256) (by omega) (by decide) (.inl rfl) (by decide) (.stop ⟨?_, rfl⟩ hTr))
    simp only [lg]; rw [ite_eq_left h0]; simp
  · rw [hP.1]; intro e he
    obtain ⟨_, rfl | rfl⟩ := mem he
    · exact ⟨wd_nodup, fun l hl => hO l (.inl hl)⟩
    · exact ⟨wd_nodup, fun l hl => hO l (.inr hl)⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      rcases (mem hx).2 with rfl | rfl <;> rcases (mem hy).2 with rfl | rfl
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
      · exact .inl (wd_disj (by omega))
      · exact .inr ⟨rfl, rfl⟩
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · refine .inr ⟨⟨6192, fun q hq => by rw [(hP q hq).2]; exact hTe⟩, fun Ts'' hT'' => next M' Ts'' hpl' (fun l h1 h2 => ?_) (fun j hj => ?_) (fun j hj => ?_) fun q hq => by rw [hT'' q hq, (hP q hq).2]⟩
    · refine hs l ?_
      rintro ⟨q, hq, x, hx, hl⟩
      rw [(hP q hq).1] at hx
      rcases (mem hx).2 with rfl | rfl
      · exact h1 hl
      · exact h2 hl
    · exact hput 0 (by omega) (wd (blk h hρ r) 128) 0 (by rw [(hP 0 (by omega)).1]; simp [lg]) j _ (by simp [wd, hj])
    · exact hput 0 (by omega) (wd (blk h hρ r) 256) 0 (by rw [(hP 0 (by omega)).1]; simp [lg]) j _ (by simp [wd, hj])

omit h hρ in
/-- The bin of the score that has the key `K`, as the text turns the key back. -/
def kbn (K : Nat) : Nat := scB (AluOp.gives_total cvS (by decide) [unk K]).choose
omit h hρ in
theorem kbn_eq {K y : Nat} (hy : cvS.gives [unk K] y = true) : scB y = kbn K := scB_det hy (AluOp.gives_total cvS (by decide) [unk K]).choose_spec
omit h hρ in
theorem kbn_ek {x : Nat} (hx : x < 65536) : kbn (ek x) = sbn x := scB_key hx (AluOp.gives_total cvS (by decide) [unk (ek x)]).choose_spec
omit h hρ in
theorem kbn_lt (K : Nat) : kbn K < 2 ^ 32 := by
  unfold kbn scB; rw [show ∀ z, (AluOp.cvt 32 16 false).apply [z] = z % 2 ^ 16 % 2 ^ 32 from fun _ => rfl]; omega

omit h hρ in
/-- The words whose key is not of the bin count nothing of the bin. -/
theorem H1t_zero {L r b0 x t : Nat} : (if kbn (bs b0 + 2048 * x + t) = b0 then num (ln L r) (fun p => kp k d ρ L r p = bs b0 + 2048 * x + t) else 0) = H1t k d ρ L r b0 x t := by
  have hb (p : Nat) (hp : kp k d ρ L r p = bs b0 + 2048 * x + t) : sbn (val k d ρ L (TopK.st L r + p)) = kbn (bs b0 + 2048 * x + t) := by rw [← hp]; exact (kbn_ek val_lt).symm
  unfold H1t
  split
  · rename_i hc
    exact num_congr fun p _ => ⟨fun h1 => ⟨(hb p h1).trans hc, h1⟩, fun h1 => h1.2⟩
  · rename_i hc
    symm
    unfold num
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p _ h1
    have h1 := of_decide_eq_true h1
    exact hc ((hb p h1.2).symm.trans h1.1)

set_option maxRecDepth 100000 in
/-- **The table keeps the bin's keys only**, and each thread reads the two counters. -/
theorem zer2 {F m0 L x rm B n b b0 : Nat} {cf : Nat → RsP} {rd O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} (hF : 2 ≤ F) (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hc : ∀ q < 1024, (cf q).b0 = b0) (hb0 : b0 < 1024) (hlo : bs b0 + 2048 * x + 2047 < 2 ^ 32)
    (hM : S3 k d h hρ L r M) (hpl : ∀ l, O l → (M l).plain) (hOt : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), O l) (hrd : ∀ l, l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 → rd l) (hE : Ex2 (blk h hρ r) (ln L r) (kp k d ρ L r) (bs b0 + 2048 * x) M)
    (hH : ∀ t < 2048, Holds4 M (blk h hρ r) (528 + 4 * t) (num (ln L r) fun p => kp k d ρ L r p = bs b0 + 2048 * x + t))
    (hT : ∀ q < 1024, Ts q = (rsD (tb h hρ r q) (cf q) 1 (2048 * x) rm (T13546 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m0)) (bs b0 + 2048 * x) (cf q).nl).next [])
    (next : ∀ M' Ts, S3 k d h hρ L r M' → (∀ l, O l → (M' l).plain) → (∀ l, (∀ t < 2048, l ∉ wd (blk h hρ r) (528 + 4 * t)) → M' l = M l) → Ex2 (blk h hρ r) (ln L r) (kp k d ρ L r) (bs b0 + 2048 * x) M' → (∀ t < 2048, Holds4 M' (blk h hρ r) (528 + 4 * t) (H1t k d ρ L r b0 x t)) →
      (∀ q < 1024, Ts q = (rsA (tb h hρ r q) (cf q) 1 (2048 * x) rm (num (ln L r) fun p => bs b0 + 2048 * x ≤ kp k d ρ L r p ∧ kp k d ρ L r p ≤ bs b0 + 2048 * x + 2047) (num (ln L r) fun p => bs b0 + 2048 * x + 2047 < kp k d ρ L r p) (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m0)) (cf q).nl).next []) →
        Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 9) Fin n (b + 1) M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 9) Fin (n + 1) b M Ts := by
  have hn := ln_le (r := r) hL2.2
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
  generalize hlo' : bs b0 + 2048 * x = lo at *
  let nE := num (ln L r) fun p => lo ≤ kp k d ρ L r p ∧ kp k d ρ L r p ≤ lo + 2047
  let nA := num (ln L r) fun p => lo + 2047 < kp k d ρ L r p
  have hnE : nE ≤ 65536 := (num_le _ _).trans hn
  have hnA : nA ≤ 65536 := (num_le _ _).trans hn
  let Te (q c1 c2 : Nat) : Tree := rsA (tb h hρ r q) (cf q) 1 (2048 * x) rm c1 c2 (T14632 (t := tb h hρ r q) (F + 1 + 1) (T12956 (t := tb h hρ r q) (F + 1 + 1) m0)) (cf q).nl
  let z1 (j : Nat) : List Eff := if kbn (lo + j) = b0 then [] else [.put (wd (blk h hρ r) (528 + 4 * j)) 0]
  let lg (q : Nat) : List Eff := z1 q ++ z1 (q + 1024)
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : ∃ i < 2, kbn (lo + (q + 1024 * i)) ≠ b0 ∧ e = .put (wd (blk h hρ r) (528 + 4 * (q + 1024 * i))) 0 := by
    simp only [lg, z1] at he
    rcases List.mem_append.1 he with he | he <;> split at he
    · cases he
    · exact ⟨0, by omega, by simpa using ‹¬_›, by simpa using he⟩
    · cases he
    · exact ⟨1, by omega, by simpa using ‹¬_›, by simpa using he⟩
  have hT' (q : Nat) (hq : q < 1024) : Ts q = .tau (zbT (win k (tb h hρ r q)) b0 (lo + q) q (.tau (zbT (win k (tb h hρ r q)) b0 (lo + (q + 1024)) (q + 1024)
      (.act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + 1408)) fun a => .act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + 1536)) fun a1 => Te q (a1.getD 0 0) (a.getD 0 0))))) := by
    have e1 : AluOp.apply (.add 32) [q, lo] = lo + q := by rw [a_add]; omega
    have e2 : AluOp.apply (.add 32) [q, 1024] = q + 1024 := by rw [a_add]; omega
    have e3 : AluOp.apply (.add 32) [q + 1024, lo] = lo + (q + 1024) := by rw [a_add]; omega
    have n1 : AluOp.apply (.setp .lt 32 false) [q, 1024] ≠ 0 := by rw [a_ltu, ind_ne]; omega
    have n2 : AluOp.apply (.setp .lt 32 false) [q + 1024, 1024] = 0 := by rw [a_ltu, ind_eq]; omega
    rw [hT q hq, T13546_next, T13548_eq, show v2 k (tb h hρ r q) = q from th_val h hq, br_pos n1, T13548_eq, hc q hq, e1, e2, e3, br_zero n2]
  have hadr {q j : Nat} (hj : j < 2048) : dis 32 ((AluOp.add 32).apply [win k (tb h hρ r q) + 1280, (AluOp.shl 32).apply [j, 2]]) 528 = win k (tb h hρ r q) + (1280 + (528 + 4 * j)) := by
    have := win_r h hρ (q := q) hr
    exact (bg_adr (y := 0) (x := j) (by omega) (by omega) (by omega)).2.2
  refine Cta.phase (B := B + 9) (R := fun q l => ∃ i < 2, l ∈ wd (blk h hρ r) (528 + 4 * (q + 1024 * i))) (A := fun _ => False) (fun q es T => es = lg q ∧ T = Te q nE nA) hpl (fun _ _ h => by cases h) (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hpl' hs hO hput htick => ?_
  · rw [hT' q hq]
    have zf {i : Nat} (hi : i < 2) {W : Tree} {s : Nat} (hW : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => ∃ i < 2, l ∈ wd (blk h hρ r) (528 + 4 * (q + 1024 * i))) (fun _ => False) [] (0 + 1024 * 0) 0 W) :
        Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => ∃ i < 2, l ∈ wd (blk h hρ r) (528 + 4 * (q + 1024 * i))) (fun _ => False) [] (0 + 1024 * 0) 0 (zbT (win k (tb h hρ r q)) b0 s (q + 1024 * i) W) := by
      refine .inr (.inl ⟨trivial, fun a _ => Free.br' (fun _ => .inr (.inl ⟨?_, fun _ _ => hW⟩)) fun _ => hW⟩)
      rw [hadr (by omega)]
      refine st_intoR h hρ (vs := [0]) (o := 528 + 4 * (q + 1024 * i)) rfl (show 528 + 4 * (q + 1024 * i) + 4 * 1 ≤ 156416 by omega) (.inl rfl) (show (528 + 4 * (q + 1024 * i)) % 4 = 0 by omega) fun i' hi' l hl => ⟨i, hi, ?_⟩
      obtain rfl : i' = 0 := by simpa using hi'
      exact hl
    exact zf (i := 0) (by omega) (zf (i := 1) (by omega) (.inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => .inl rfl⟩)⟩)))
  · refine Ww.lanes (P := fun q es T => es = lg q ∧ T = Te q nE nA) (n := B + 8) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact rfl
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    beta_reduce
    rw [hT' q' hq1]
    have hw' := win_r h hρ (q := q') hr
    have zr {j n' : Nat} {es : List Eff} {W : Tree} (hj : j < 2048) (hW : Lw (eb h hρ r) M (fun t l => rd l ∧ (false = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ i < 2, l ∈ wd (blk h hρ r) (528 + 4 * (t' + 1024 * i))) q' (fun es T => es = lg q' ∧ T = Te q' nE nA) n' (es ++ z1 j) W) :
        Lw (eb h hρ r) M (fun t l => rd l ∧ (false = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ i < 2, l ∈ wd (blk h hρ r) (528 + 4 * (t' + 1024 * i))) q' (fun es T => es = lg q' ∧ T = Te q' nE nA) (n' + 2) es (zbT (win k (tb h hρ r q')) b0 (lo + j) j W) := by
      refine Lw.pick (AluOp.gives_total _ (by decide) _) fun y hy => ?_
      have := kbn_lt (lo + j)
      beta_reduce
      rw [List.getD_cons_zero, kbn_eq hy, a_eq, Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (show b0 < 2 ^ 32 by omega), ind_iff (show b0 = kbn (lo + j) ↔ kbn (lo + j) = b0 from eq_comm)]
      refine Lw.br' (fun hc => ?_) fun hc => ?_
      · have hc := ind_eq.1 hc
        rw [hadr hj]
        refine Lw.stR h hρ (n := n') (vs := [0]) (o := 528 + 4 * j) rfl (show 528 + 4 * j + 4 * 1 ≤ 156416 by omega) (.inl rfl) (show (528 + 4 * j) % 4 = 0 by omega) ?_
        simp only [z1, ite_eq_right hc] at hW
        simpa using hW
      · have hc := ind_ne.1 hc
        simp only [z1, ite_eq_left hc, List.append_nil] at hW
        exact hW.mono (by omega)
    have hrw {o : Nat} (ho : o = 128 ∨ o = 256) : ∀ l ∈ wd (blk h hρ r) o, rd l ∧ (false = true → b ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q' → ¬∃ i < 2, l ∈ wd (blk h hρ r) (528 + 4 * (t' + 1024 * i)) := fun l hl =>
      ⟨hrd l (by rcases ho with rfl | rfl; exacts [.inl hl, .inr hl]), (fun h => by cases h), id, by simp, fun t' _ _ ⟨i, _, hl'⟩ => wd_disj (o := o) (o' := 528 + 4 * (t' + 1024 * i)) (by omega) l hl hl'⟩
    have hof {o : Nat} (ho : o = 128 ∨ o = 256) : ∀ l ∈ wd (blk h hρ r) o, ∀ y ∈ lg q', l ∉ y.locs := fun l hl y hy => by
      obtain ⟨i, _, _, rfl⟩ := mem hy; exact wd_disj (o := o) (o' := 528 + 4 * (q' + 1024 * i)) (by omega) l hl
    refine .tau (n := B + 7) (zr (n' := B + 5) (es := []) (j := q') (by omega) (.tau (n := B + 4) (zr (n' := B + 2) (es := [] ++ z1 q') (j := q' + 1024) (by omega) ?_)))
    rw [List.nil_append]
    refine Lw.ldR h hρ (n := B + 1) (o := 128) (m := 1) (x := fun _ => nA) (by omega) (by omega) (by omega) (by omega) (fun i hi => ⟨?_, by omega⟩) (fun i hi l hl => ?_) (Lw.ldR h hρ (n := B) (o := 256) (m := 1) (x := fun _ => nE) (by omega) (by omega) (by omega) (by omega) (fun i hi => ⟨?_, by omega⟩) (fun i hi l hl => ?_) (.stop ⟨rfl, rfl⟩ rfl))
    · obtain rfl : i = 0 := by omega
      exact hE.a
    · obtain rfl : i = 0 := by omega
      exact ⟨hrw (.inl rfl) l hl, hof (.inl rfl) l hl⟩
    · obtain rfl : i = 0 := by omega
      exact hE.e
    · obtain rfl : i = 0 := by omega
      exact ⟨hrw (.inr rfl) l hl, hof (.inr rfl) l hl⟩
  · rw [hP.1]; intro e he
    obtain ⟨i, hi, _, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => hOt _ (by omega) l hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨i, hi, _, rfl⟩ := mem hx; obtain ⟨i', hi', _, rfl⟩ := mem hy
      by_cases e : q + 1024 * i = q' + 1024 * i'
      · rw [e]; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · have hs' (l : Loc) (hl : ∀ t < 2048, l ∉ wd (blk h hρ r) (528 + 4 * t)) : M' l = M l := by
      refine hs l ?_
      rintro ⟨q, hq, x, hx, hl'⟩
      rw [(hP q hq).1] at hx
      obtain ⟨i, hi, _, rfl⟩ := mem hx; exact hl _ (by omega) hl'
    have keep {o v : Nat} (ho : o + 4 ≤ 528 ∨ 8720 ≤ o) (hv : Holds4 M (blk h hρ r) o v) : Holds4 M' (blk h hρ r) o v := fun j hj => by
      rw [hs' _ fun t ht hl => ?_]; exact hv j hj
      obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega
    refine .inr ⟨⟨7827, fun q hq => by rw [(hP q hq).2]; exact rs_arr0⟩, fun Ts'' hT'' => next M' Ts'' (hM.tab h hρ (fun t ht l hl => hpl' l (hOt t ht l hl)) hs') hpl' hs' ⟨keep (by omega) hE.a, keep (by omega) hE.e, fun y hy => ?_, fun hAE => ?_, fun hAE => ?_⟩ (fun t ht => ?_) fun q hq => by rw [hT'' q hq, (hP q hq).2]⟩
    · obtain ⟨v, h1, h2⟩ := hE.slot y hy; exact ⟨v, h1, keep (by omega) h2⟩
    · obtain ⟨f, h1, h2⟩ := hE.front hAE; exact ⟨f, fun y hy => ⟨(h1 y hy).1, (h1 y hy).2.1, keep (by omega) (h1 y hy).2.2⟩, h2⟩
    · obtain ⟨f, h1, h2⟩ := hE.back hAE; exact ⟨f, fun y hy => ⟨(h1 y hy).1, (h1 y hy).2.1, keep (by omega) (h1 y hy).2.2⟩, h2⟩
    · rw [← H1t_zero, hlo']
      split
      · rename_i hc
        intro j hj
        rw [hs _ ?_]; exact hH t ht j hj
        rintro ⟨q, hq, x, hx, hl⟩
        rw [(hP q hq).1] at hx
        obtain ⟨i, hi, hne, rfl⟩ := mem hx
        obtain ⟨_, _, e⟩ := wd_mem.1 hl
        have := sr_inj e
        obtain rfl : t = q + 1024 * i := by omega
        exact hne hc
      · rename_i hc
        intro j hj
        refine hput (t % 1024) (by omega) (wd (blk h hρ r) (528 + 4 * t)) 0 ?_ j _ (by simp [wd, hj])
        rw [(hP _ (by omega)).1]
        simp only [lg, z1]
        obtain e | e : t = t % 1024 ∨ t = t % 1024 + 1024 := by omega
        · exact List.mem_append_left _ (by rw [← e, ite_eq_right hc]; exact .head _)
        · exact List.mem_append_right _ (by rw [← e, ite_eq_right hc]; exact .head _)
end

end
end Lachesis.TopK
#print axioms Lachesis.TopK.cnt2
#print axioms Lachesis.TopK.zer2
#print axioms Lachesis.TopK.ctr2
