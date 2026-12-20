import Tactics.Run

/-! The indices of an induction at `m + t`, shared by the tactics of recursions and generating functions (11, 12
and 13). -/

namespace Tactics.Shared

/-- `m + t`, `m` for 0. -/
def offset (t : Nat) : String := if t == 0 then "m" else s!"m + {t}"

/-- The numbers from `lo` to below `hi`. -/
def range (lo hi : Nat) : List Nat := (List.range (hi - lo)).map (· + lo)

/-- `show m + t - k = m + (t - k) by omega` for lo ≤ t ≤ hi and the lags k ≤ t, with `lt` also
`show m + (t - k) < m + t by omega`: the rewrites of the indices of a recursion unfolded at m + t. Each one once, in
the order they come. -/
def indexShows (lo hi : Nat) (lags : List Nat) (lt : Bool) : List String := Id.run do
  let mut shows : Array String := #[]
  for t in range lo (hi + 1) do
    for k in lags do
      if k ≤ t then
        let index := s!"show m + {t} - {k} = {offset (t - k)} by omega"
        unless shows.contains index do shows := shows.push index
        if lt then
          let below := s!"show {offset (t - k)} < m + {t} by omega"
          unless shows.contains below do shows := shows.push below
  return shows.toList

end Tactics.Shared
