"""FlashAttention's own causal call, on tensors without data, so that its own host code picks the build and CuTe DSL compiles it: no GPU is touched."""
import argparse, sys, types
from pathlib import Path

ap = argparse.ArgumentParser()
ap.add_argument('--source', required=True, help='a checkout of flash-attention')
for name, value in dict(batch=4, heads=32, kv_heads=32, queries=8192, keys=8192, head_dim=128, head_dim_v=0, grad=1, lse=0).items():
    ap.add_argument('--' + name, type=int, default=value)
a = ap.parse_args()
# `flash_attn/__init__.py` imports the kernels of older versions, which are not built here: only `flash_attn.cute` is needed
package = types.ModuleType('flash_attn')
package.__path__ = [str(Path(a.source) / 'flash_attn')]
sys.modules['flash_attn'] = package

import torch
from torch._subclasses.fake_tensor import FakeTensorMode
import cutlass  # noqa: F401
import flash_attn.cute.interface as fa

select = fa._get_fwd_config
def shown(**facts):
    config, inputs = select(**facts)
    print('CONFIG', config)
    return config, inputs
fa._get_fwd_config = shown

with FakeTensorMode():
    def tensor(rows, heads, columns=a.head_dim):
        return torch.empty(a.batch, rows, heads, columns, device='cuda', dtype=torch.bfloat16, requires_grad=bool(a.grad))
    fa.flash_attn_func(tensor(a.queries, a.heads), tensor(a.keys, a.kv_heads), tensor(a.keys, a.kv_heads, a.head_dim_v or a.head_dim), causal=True, return_lse=bool(a.lse))
