import Heisenberg.SevenLayersCheck
import Heisenberg.SevenLayersCert0
import Heisenberg.SevenLayersCert2
import Heisenberg.SevenLayersCert3
import Heisenberg.SevenLayersCert4

namespace Heisenberg.Seven.Layers

theorem verified0 (i j : I) : Local 0 cert0 i j := check_local 0 cert0 checked0 i j

theorem verified2 (i j : I) : Local 2 cert2 i j := check_local 2 cert2 checked2 i j

theorem verified3 (i j : I) : Local 3 cert3 i j := check_local 3 cert3 checked3 i j

theorem verified4 (i j : I) : Local 4 cert4 i j := check_local 4 cert4 checked4 i j

end Heisenberg.Seven.Layers
