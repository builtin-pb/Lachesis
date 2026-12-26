import Tools.Decode.Command

/-! # `decode_kernel` on a small text

Two calls of a runtime function with their parameters, a block's own register, a loop, a global and a parameter. -/

namespace Lachesis.Tests.DecodeKernel

def text : String := "
.version 9.3
.target sm_100a
.address_size 64
.global .align 4 .u32 count = 7;
.extern .func (.param .b32 r) vprintf (.param .b64 a, .param .b64 b);
.visible .entry k(.param .u64 out)
{
	.reg .b32 %r<6>;
	.reg .b64 %rd<3>;
	.reg .pred %p<2>;
	ld.param.u64 %rd1, [out];
	mov.u32 %r1, %tid.x;
$L_loop:
	{
	.param .b64 x;
	.param .b64 y;
	.param .b32 z;
	st.param.b64 [x], %rd1;
	st.param.b64 [y], %rd1;
	call.uni (z), vprintf, (x, y);
	}
	mov.u32 %r2, 1;
	{
	.reg .b32 %r1;
	mov.b32 %r1, 5;
	add.u32 %r3, %r1, %r2;
	}
	{
	.param .b64 x;
	.param .b32 z;
	st.param.b64 [x], %rd1;
	call.uni (z), vprintf, (x, x);
	}
	add.u32 %r1, %r1, %r3;
	setp.lt.u32 %p1, %r1, 100;
	@%p1 bra $L_loop;
	ld.global.u32 %r4, [count];
	st.global.u32 [%rd1+4], %r4;
	ret;
}
"

decode_kernel text

example : text.line 0 = (none, .ld .weak (.sp .param) 8 [1] (.imm (2 ^ 18))) := rfl

/-- info: 'Lachesis.Tests.DecodeKernel.text.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms text.decoded

end Lachesis.Tests.DecodeKernel
