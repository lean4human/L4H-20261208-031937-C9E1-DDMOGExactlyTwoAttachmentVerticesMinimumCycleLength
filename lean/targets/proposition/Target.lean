import Mathlib

open scoped BigOperators

/-- A position records the component cycle and the vertex in its directed cyclic order. -/
abbrev TwoNodePosition (p L : ℕ) := Fin p × Fin L

/-- Internal incoming label minus outgoing label. The base order cancels in the difference. -/
def twoNodeCycleWeight {p L : ℕ} [NeZero L]
    (offset : TwoNodePosition p L → ℤ) (x : TwoNodePosition p L) : ℤ :=
  offset (x.1, x.2 - 1) - offset (x.1, x.2 + 1)

/-- Each nonzero weight magnitude names one attachment vertex on the base. -/
def twoNodeAttachmentLabels {p L : ℕ} [NeZero L]
    (offset : TwoNodePosition p L → ℤ) : Finset ℤ :=
  (Finset.univ.image fun x => |twoNodeCycleWeight offset x|).erase 0

/-- The base receives the labels on the positive side and sends arcs to the negative side. -/
def twoNodeSideSum {p L : ℕ} [NeZero L] (n : ℕ)
    (offset : TwoNodePosition p L → ℤ) (a : ℤ) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x => twoNodeCycleWeight offset x = a), ((n : ℤ) + offset x)

/-- The unshifted weighted-join conditions for exactly two base attachment vertices.
The offsets run through 1,...,pL, so the actual cycle labels run through n+1,...,n+pL.
An edgeless DDM base realizes each admissible base order n. -/
def twoNodeOrnamentLengths (p : ℕ) : Set ℕ :=
  {L | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ (n : ℕ) (offset : TwoNodePosition p L → ℤ),
      Set.BijOn offset Set.univ (Set.Icc (1 : ℤ) (Fintype.card (TwoNodePosition p L) : ℤ)) ∧
        (twoNodeAttachmentLabels offset).card = 2 ∧
        ∀ a ∈ twoNodeAttachmentLabels offset,
          a ≤ (n : ℤ) ∧ twoNodeSideSum n offset a = twoNodeSideSum n offset (-a)}

/-- Question 1.10 at two attachment vertices, with both attainment and the lower bound. -/
def wishpool_target_prop : Prop :=
  ∀ p : ℕ, 0 < p →
    IsLeast (twoNodeOrnamentLengths p)
      (if p = 1 then 8 else if 4 ∣ p ∨ (Odd p ∧ 5 ≤ p) then 3 else 4)
