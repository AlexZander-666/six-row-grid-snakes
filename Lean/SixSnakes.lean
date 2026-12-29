import GridAudit
import Contract
import Refine
import Rows
namespace Six
open P278
theorem simulation : Join.TableSimulation := Bridge.bridge Bridge.rows
theorem area : Area := Join.board_area simulation
theorem distribution : Distribution := fun y => Join.rational y simulation
theorem exactCounts : Exact := Join.totals simulation
theorem asymptotics : Asymptotics := Join.leading simulation
theorem exponential : Exponential := Join.rate simulation
theorem complete : Complete := Join.answer simulation
end Six
#print axioms Six.area
#print axioms Six.distribution
#print axioms Six.exactCounts
#print axioms Six.asymptotics
#print axioms Six.exponential
#print axioms Six.complete
