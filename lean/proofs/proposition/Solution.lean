-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Words.Cartesian.TernarySquareFreeCode

open D5.S1.Words.Cartesian.TernarySquareFreeCode (Shape cartesian shibata_ternary_witness)

-- The fixed upstream equation exposes its private first-minimum scan.
open private minIndex from D5.S1.Words.Cartesian.TernarySquareFreeCode.cartesian.eq_def

private theorem minIndex_agrees (w : Nat → Fin 3) (i last : Nat) :
    minIndex w i last = shibataMinIndex w i last := by
  induction last with
  | zero => simp only [minIndex, shibataMinIndex]
  | succ last ih => simp only [minIndex, shibataMinIndex, ih]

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
      -- Align the first-minimum indices before applying the induction hypotheses.
      rw [shibataCartesianTree, cartesian]
      simp only [toUpstreamShape, minIndex_agrees]
      rw [ih r (by omega) i, ih (last - r) (by omega) (i + r + 1)]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  obtain ⟨w, avoids⟩ := shibata_ternary_witness
  refine ⟨w, ?_⟩
  intro i h hh equalTrees
  apply avoids i h hh
  simpa only [cartesianTree_agrees] using congrArg toUpstreamShape equalTrees
