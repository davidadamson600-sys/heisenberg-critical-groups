import Heisenberg.FiveLayersCheck
import Heisenberg.FiveLayersCert0
import Heisenberg.FiveLayersCert2
import Heisenberg.FiveLayersCert3

namespace Heisenberg.Five.Layers

theorem verified0 (i j : I) : Local 0 cert0 i j := check_local 0 cert0 checked0 i j

theorem verified2 (i j : I) : Local 2 cert2 i j := check_local 2 cert2 checked2 i j

theorem verified3 (i j : I) : Local 3 cert3 i j := check_local 3 cert3 checked3 i j

end Heisenberg.Five.Layers
