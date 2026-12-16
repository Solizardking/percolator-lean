import Percolator.Verify.AbstractCoreSpecIdK
import Percolator.Verify.AbstractOiLeRawBase

/-!
# `OiRaw` Frame Kernels (Issue #135) -- re-export

The `QOiRaw` identity-frame kernels live in `AbstractCoreSpecIdK`, below the universal towers, so the exact
`Core` specs can use them. This module re-exports them under their original namespace.
-/

namespace Percolator.Verify.AbstractOiLeRawIdK

export Percolator.Verify.AbstractCoreSpecIdK (SfOR safeOR IdK.store64_OR IdK.add64_OR IdK.sub64_OR IdK.store8_OR
  sweep_oiRaw sync_oiRaw_idk debit_oiRaw_idk credit_oiRaw_idk cml_oiRaw_idk wos_oiRaw_idk sfl_oiRaw_idk
  rfp_oiRaw_idk mds_oiRaw_idk mdcs_oiRaw_idk csg_oiRaw_idk realize_oiRaw_idk tail_oiRaw_idk settle_oiRaw_idk
  free_oiRaw settle_oiRaw)

end Percolator.Verify.AbstractOiLeRawIdK
