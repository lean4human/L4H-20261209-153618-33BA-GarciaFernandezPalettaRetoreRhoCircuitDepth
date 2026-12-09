import Mathlib

private def rhoDepthBond (j : ℕ) : ℕ × ℕ := (j, j + 1)

/-- The gate occurrences in chronological order from Lemma 1, with one-based sites. -/
private def rhoDepthGates (n : ℕ) (positions : Finset ℕ) : List (ℕ × ℕ) :=
  let bonds := (List.range (n - 1)).map Nat.succ
  [(n, n)] ++ bonds.reverse.map rhoDepthBond ++ [(1, 1)] ++
    (bonds.filter fun j => decide (j ∈ positions)).map rhoDepthBond

private def rhoDepthOverlap (a b : ℕ × ℕ) : Prop :=
  a.1 ≤ b.2 ∧ b.1 ≤ a.2

/-- A schedule preserves the order of each pair of gate occurrences sharing a site. -/
private def rhoDepthFits (gates : List (ℕ × ℕ)) (d : ℕ) : Prop :=
  ∃ layer : Fin gates.length → Fin d,
    ∀ i j : Fin gates.length, i.val < j.val →
      rhoDepthOverlap (gates.get i) (gates.get j) →
      (layer i).val < (layer j).val

private def rhoDepthValid (n : ℕ) (positions : Finset ℕ) : Prop :=
  ∀ j ∈ positions, 1 ≤ j ∧ j < n

/-- Eq. (72), enumerated in increasing site order. -/
private def rhoDepthCentered (n r : ℕ) : Finset ℕ :=
  (Finset.range r).image (fun k => (n + 1) / 2 + 1 - r + 2 * k)

/-- The sharp depth bound for the two allowed inhomogeneities and the placements in Eq. (72). -/
def wishpool_target_prop : Prop :=
  (∀ n : ℕ, 2 ≤ n →
    rhoDepthFits (rhoDepthGates n ∅) (n + 1) ∧
      ∀ positions : Finset ℕ, rhoDepthValid n positions →
        ∀ d : ℕ, rhoDepthFits (rhoDepthGates n positions) d → n + 1 ≤ d) ∧
  ∀ n r : ℕ, Odd n → 1 ≤ r → r ≤ (n - 1) / 2 →
    let positions := rhoDepthCentered n r
    rhoDepthValid n positions ∧ positions.card = r ∧
      rhoDepthFits (rhoDepthGates n positions) (n + 1)
