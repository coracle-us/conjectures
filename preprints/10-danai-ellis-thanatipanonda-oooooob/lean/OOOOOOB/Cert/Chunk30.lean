import OOOOOOB.CertTree

namespace OOOOOOB

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem sub30_ok : sub30.all (checkNode certTree) = true := rfl

end OOOOOOB
