-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Words.Cartesian.TernarySquareFreeCode

open D5.S1.Words.Cartesian.TernarySquareFreeCode (Shape cartesian shibata_ternary_witness)

private def toUpstreamShape : ShibataCartesianShape → Shape
  | .empty => .empty
  | .node left right => .node (toUpstreamShape left) (toUpstreamShape right)

private theorem cartesianTree_agrees (w : Nat → Fin 3) (i n : Nat) :
    toUpstreamShape (shibataCartesianTree w i n) = cartesian w i n := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases n with
    | zero => simp [shibataCartesianTree, cartesian, toUpstreamShape]
    | succ last =>
      let r := shibataMinIndex w i last
      have hr : r ≤ last := shibataMinIndex_le w i last
      -- Both definitions use the same scan for the first minimum.
      rw [shibataCartesianTree, cartesian]
      change
        Shape.node
          (toUpstreamShape (shibataCartesianTree w i r))
          (toUpstreamShape (shibataCartesianTree w (i + r + 1) (last - r))) =
        Shape.node
          (cartesian w i r)
          (cartesian w (i + r + 1) (last - r))
      rw [ih r (by omega) i, ih (last - r) (by omega) (i + r + 1)]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  obtain ⟨w, avoids⟩ := shibata_ternary_witness
  refine ⟨w, ?_⟩
  intro i h hh equalTrees
  apply avoids i h hh
  simpa only [cartesianTree_agrees] using congrArg toUpstreamShape equalTrees
