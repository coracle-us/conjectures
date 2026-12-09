import OOOOOOB.CertTree

namespace OOOOOOB

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem sub11_ok : sub11.all (checkNode certTree) = true := rfl

end OOOOOOB
