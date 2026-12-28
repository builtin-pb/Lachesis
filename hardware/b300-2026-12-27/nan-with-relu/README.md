# `.relu` of -0 in conversions to `.f16`

**A B300 converts -0 to +0 with `.relu`, in each form tried:** both halves of `cvt.rn.relu.f16x2.f32`, `cvt.rn.relu.f16.f32`, and either after a `neg.f32`. PTX says that `.relu` "clamps the result to 0 if negative" (S:20113), which leaves -0 open. The model takes it to +0 (`Lachesis/Front/Compute.lean`), and the bins of [Kernels/TopK](../../../Lachesis/Kernels/TopK/host.md)'s top-k rest on it.

[out.txt](out.txt), one run on a B300, the text compiled by the driver: all 256 pairs of 16 inputs, among them zeros of both signs, numbers that round to a zero or a subnormal half, ones, infinities and NaNs of both signs. An input gave the same half in every pair that it was in. A NaN gave `0x7fff`, a negative number +0, -∞ too. The control, the same conversion without `.relu`, keeps -0.

Not tried: ptxas's builds, other formats, and `.rz`.

Rerun, here, with one GPU visible: `python3 run.py` ([k.ptx](k.ptx), [run.py](run.py)). The recorded run read the same `k.ptx` by its full path.
