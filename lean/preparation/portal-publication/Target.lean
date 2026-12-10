import Mathlib

/-- The shape retains the left and right subtrees and omits the letters. -/
inductive ShibataCartesianShape where
  | empty
  | node (left right : ShibataCartesianShape)

/-- Scan offsets 0 through the given last offset, keeping the earliest minimum. -/
def shibataMinIndex (w : Nat → Fin 3) (i : Nat) : Nat → Nat
  | 0 => 0
  | last + 1 =>
    let r := shibataMinIndex w i last
    if (w (i + (last + 1))).val < (w (i + r)).val then last + 1 else r

theorem shibataMinIndex_le (w : Nat → Fin 3) (i last : Nat) :
    shibataMinIndex w i last ≤ last := by
  induction last with
  | zero => simp [shibataMinIndex]
  | succ last ih =>
    simp only [shibataMinIndex]
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le ih

/-- Split a window at its first minimum and recurse on both sides. -/
def shibataCartesianTree (w : Nat → Fin 3) (i n : Nat) : ShibataCartesianShape :=
  match n with
  | 0 => .empty
  | last + 1 =>
    let r := shibataMinIndex w i last
    have hr := shibataMinIndex_le w i last
    .node (shibataCartesianTree w i r) (shibataCartesianTree w (i + r + 1) (last - r))
termination_by n
decreasing_by all_goals dsimp [r]; omega

def wishpool_target_prop : Prop :=
  ∃ w : Nat → Fin 3, ∀ i h : Nat, 3 ≤ h →
    shibataCartesianTree w i h ≠ shibataCartesianTree w (i + h) h
