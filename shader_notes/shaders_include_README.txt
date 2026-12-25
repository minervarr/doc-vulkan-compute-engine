# SPDX-License-Identifier: AGPL-3.0-only
GLSL include library (to be written in milestones V6-V8, see docs/04_plan_de_trabajo.tex):
  math64.glsl   own double-precision sin/cos/exp/log (GLSL has none), double-double arithmetic, integer helpers
  random.glsl   counter-based (stateless) random numbers: same index, same value, on any device
  scan.glsl     parallel prefix scan over a user-supplied associative operation
  complex.glsl  complex arithmetic (float and double)
Kernels include them with  #extension GL_GOOGLE_include_directive : enable  and  #include "vkc/math64.glsl".
