import Cuts
namespace Tower
def inputs : List Input := ((include_str "cuts.txt").trim.splitOn "\n").map fun l =>
  ((l.splitOn " ").map String.toInt!).toArray
end Tower
