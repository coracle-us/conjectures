import OOOOOOB.CertTree

namespace OOOOOOB

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem sub05_ok : sub05.all (checkNode certTree) = true := rfl

end OOOOOOB
