import Target

private def rhoBond (j : ℕ) : ℕ × ℕ := (j, j + 1)

private def rhoGates (n : ℕ) (positions : Finset ℕ) : List (ℕ × ℕ) :=
  let bonds := (List.range (n - 1)).map Nat.succ
  [(n, n)] ++ bonds.reverse.map rhoBond ++ [(1, 1)] ++
    (bonds.filter fun j => decide (j ∈ positions)).map rhoBond

private def rhoOverlap (a b : ℕ × ℕ) : Prop :=
  a.1 ≤ b.2 ∧ b.1 ≤ a.2

private def rhoFits (gates : List (ℕ × ℕ)) (d : ℕ) : Prop :=
  ∃ layer : Fin gates.length → Fin d,
    ∀ i j : Fin gates.length, i.val < j.val →
      rhoOverlap (gates.get i) (gates.get j) → (layer i).val < (layer j).val

private def rhoValid (n : ℕ) (positions : Finset ℕ) : Prop :=
  ∀ j ∈ positions, 1 ≤ j ∧ j < n

private def rhoCentered (n r : ℕ) : Finset ℕ :=
  (Finset.range r).image (fun k => (n + 1) / 2 + 1 - r + 2 * k)

private def rhoDescendingBonds (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range (n - 1)).map Nat.succ).reverse.map rhoBond

private def rhoCore (n : ℕ) : List (ℕ × ℕ) :=
  (n,n) :: (rhoDescendingBonds n ++ [(1,1)])

private def rhoTailBonds (n : ℕ) (positions : Finset ℕ) : List ℕ :=
  ((List.range (n - 1)).map Nat.succ).filter fun j => decide (j ∈ positions)

private theorem rho_split (n : ℕ) (positions : Finset ℕ) :
    rhoGates n positions = rhoCore n ++ (rhoTailBonds n positions).map rhoBond := by
  simp [rhoGates, rhoCore, rhoDescendingBonds, rhoTailBonds, List.append_assoc]

private theorem rho_core_length (n : ℕ) (hn : 1 ≤ n) :
    (rhoCore n).length = n + 1 := by
  simp only [rhoCore, List.length_cons, List.length_append, List.length_nil,
    rhoDescendingBonds, List.length_map, List.length_reverse, List.length_range]
  omega

private def rhoCoreGate (n i : ℕ) : ℕ × ℕ :=
  if i = 0 then (n,n) else if i = n then (1,1) else rhoBond (n - i)

private theorem rho_core_get (n : ℕ) (hn : 2 ≤ n) (i : ℕ)
    (hi : i < (rhoCore n).length) : (rhoCore n)[i] = rhoCoreGate n i := by
  have hsize := rho_core_length n (by omega)
  have hmid : (rhoDescendingBonds n).length = n - 1 := by simp [rhoDescendingBonds]
  cases i with
  | zero => rfl
  | succ k =>
    have hk' : k < (rhoDescendingBonds n ++ [(1,1)]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil, hmid]
      omega
    change (rhoDescendingBonds n ++ [(1,1)])[k] = _
    by_cases hk : k < n - 1
    · rw [List.getElem_append_left (by omega : k < (rhoDescendingBonds n).length)]
      unfold rhoDescendingBonds
      rw [List.getElem_map, List.getElem_reverse, List.getElem_map, List.getElem_range]
      simp only [List.length_map, List.length_range, rhoCoreGate, Nat.succ_ne_zero, ite_false]
      have hne : k + 1 ≠ n := by omega
      rw [ite_eq_right hne]
      congr 1
      omega
    · have heq : k + 1 = n := by omega
      rw [List.getElem_append_right (by omega : (rhoDescendingBonds n).length ≤ k)]
      have hidx : k - (rhoDescendingBonds n).length = 0 := by omega
      simp [rhoCoreGate, heq, hidx, show n ≠ 0 by omega]

private theorem rho_core_overlap_succ (n i : ℕ) (hn : 2 ≤ n) (hi : i < n) :
    rhoOverlap (rhoCoreGate n i) (rhoCoreGate n (i + 1)) := by
  by_cases hz : i = 0
  · subst i
    simp [rhoCoreGate, rhoBond, rhoOverlap, show 1 ≠ n by omega]
    omega
  by_cases he : i + 1 = n
  · have hl : rhoCoreGate n i = rhoBond 1 := by
      simp only [rhoCoreGate, hz, show i ≠ n by omega, ite_false]
      rw [show n - i = 1 by omega]
    have hr : rhoCoreGate n (i + 1) = (1,1) := by
      rw [he]
      simp [rhoCoreGate, show n ≠ 0 by omega]
    rw [hl, hr]
    simp [rhoOverlap, rhoBond]
  · have hl : rhoCoreGate n i = rhoBond (n - i) := by
      simp [rhoCoreGate, hz, show i ≠ n by omega]
    have hr : rhoCoreGate n (i + 1) = rhoBond (n - (i + 1)) := by
      simp [rhoCoreGate, he]
    rw [hl, hr]
    change n - i ≤ n - (i + 1) + 1 ∧ n - (i + 1) ≤ n - i + 1
    omega

private theorem rho_lower (n : ℕ) (hn : 2 ≤ n) (positions : Finset ℕ) (d : ℕ)
    (hf : rhoFits (rhoGates n positions) d) : n + 1 ≤ d := by
  rw [rho_split] at hf
  obtain ⟨layer, hlayer⟩ := hf
  have hlen := rho_core_length n (by omega)
  let idx (i : ℕ) (hi : i ≤ n) :
      Fin (rhoCore n ++ (rhoTailBonds n positions).map rhoBond).length :=
    ⟨i, by rw [List.length_append, hlen]; omega⟩
  have hinc (i : ℕ) (hi : i < n) :
      (layer (idx i (by omega))).val < (layer (idx (i + 1) (by omega))).val := by
    apply hlayer
    · change i < i + 1
      omega
    change rhoOverlap
      (getElem (rhoCore n ++ (rhoTailBonds n positions).map rhoBond) i (idx i (by omega)).isLt)
      (getElem (rhoCore n ++ (rhoTailBonds n positions).map rhoBond) (i + 1)
        (idx (i + 1) (by omega)).isLt)
    rw [List.getElem_append_left (by omega : i < (rhoCore n).length),
      List.getElem_append_left (by omega : i + 1 < (rhoCore n).length),
      rho_core_get n hn, rho_core_get n hn]
    exact rho_core_overlap_succ n i hn hi
  have hstep (i : ℕ) (hi : i ≤ n) : i ≤ (layer (idx i hi)).val := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h₁ := ih (by omega)
      have h₂ := hinc i (by omega)
      omega
  have hlast := hstep n le_rfl
  have hbound := (layer (idx n le_rfl)).isLt
  omega

private theorem rho_tail_mem {n : ℕ} {positions : Finset ℕ} {j : ℕ}
    (hj : j ∈ rhoTailBonds n positions) : j ∈ positions := by
  have h := (List.mem_filter.1 hj).2
  exact of_decide_eq_true h

private theorem rho_tail_nodup (n : ℕ) (positions : Finset ℕ) :
    (rhoTailBonds n positions).Nodup := by
  unfold rhoTailBonds
  exact (List.nodup_range.map Nat.succ_injective).filter _

private theorem rho_core_tail_layer {n i j : ℕ} (hi : i ≤ n)
    (hj₂ : 2 ≤ j) (hjₙ : j < n) (h : rhoOverlap (rhoCoreGate n i) (rhoBond j)) :
    i < n - j + 2 := by
  by_cases hz : i = 0
  · omega
  by_cases he : i = n
  · subst i
    simp only [rhoCoreGate, show n ≠ 0 by omega, ite_false, ite_true, rhoOverlap, rhoBond] at h
    omega
  · simp only [rhoCoreGate, hz, he, ite_false, rhoOverlap, rhoBond] at h
    omega

private theorem rho_schedule (n : ℕ) (hn : 2 ≤ n) (positions : Finset ℕ)
    (hrange : ∀ j ∈ positions, 2 ≤ j ∧ j < n)
    (hspace : ∀ a ∈ positions, ∀ b ∈ positions, a ≠ b → a + 1 < b ∨ b + 1 < a) :
    rhoFits (rhoGates n positions) (n + 1) := by
  rw [rho_split]
  let tail := rhoTailBonds n positions
  have hc := rho_core_length n (by omega)
  have htail (i : Fin (rhoCore n ++ tail.map rhoBond).length)
      (hi : (rhoCore n).length ≤ i.val) : i.val - (rhoCore n).length < tail.length := by
    have hi' : i.val < (rhoCore n).length + tail.length :=
      Nat.lt_of_lt_of_eq i.isLt (by simp)
    omega
  have hmem (i : Fin (rhoCore n ++ tail.map rhoBond).length)
      (hi : (rhoCore n).length ≤ i.val) :
      tail[i.val - (rhoCore n).length]'(htail i hi) ∈ positions :=
    rho_tail_mem (List.getElem_mem (htail i hi))
  let layer (i : Fin (rhoCore n ++ tail.map rhoBond).length) : Fin (n + 1) :=
    if hi : i.val < (rhoCore n).length then ⟨i.val, by omega⟩
    else
      let h := Nat.le_of_not_gt hi
      let j := tail[i.val - (rhoCore n).length]'(htail i h)
      ⟨n - j + 2, by have hj := (hrange j (hmem i h)).1; omega⟩
  refine ⟨layer, ?_⟩
  intro i j hij hov
  change rhoOverlap (rhoCore n ++ tail.map rhoBond)[i.val]
    (rhoCore n ++ tail.map rhoBond)[j.val] at hov
  by_cases hj : j.val < (rhoCore n).length
  · have hi : i.val < (rhoCore n).length := hij.trans hj
    simpa only [layer, dite_eq_left hi, dite_eq_left hj] using hij
  · have hj' := Nat.le_of_not_gt hj
    have hgetj : (rhoCore n ++ tail.map rhoBond)[j.val] =
        rhoBond (tail[j.val - (rhoCore n).length]'(htail j hj')) := by
      rw [List.getElem_append_right hj', List.getElem_map]
    rw [hgetj] at hov
    have hrg := hrange _ (hmem j hj')
    by_cases hi : i.val < (rhoCore n).length
    · rw [List.getElem_append_left hi, rho_core_get n hn] at hov
      simp only [layer, dite_eq_left hi, dite_eq_right hj]
      exact rho_core_tail_layer (by omega) hrg.1 hrg.2 hov
    · have hi' := Nat.le_of_not_gt hi
      have hgeti : (rhoCore n ++ tail.map rhoBond)[i.val] =
          rhoBond (tail[i.val - (rhoCore n).length]'(htail i hi')) := by
        rw [List.getElem_append_right hi', List.getElem_map]
      rw [hgeti] at hov
      have hnd : tail.Nodup := rho_tail_nodup n positions
      have hne : tail[i.val - (rhoCore n).length]'(htail i hi') ≠
          tail[j.val - (rhoCore n).length]'(htail j hj') := by
        intro he
        have hidx := hnd.eq_of_getElem_eq (htail i hi') (htail j hj') he
        omega
      have hs := hspace _ (hmem i hi') _ (hmem j hj') hne
      unfold rhoOverlap rhoBond at hov
      exact False.elim (by omega)

theorem wishpool_solution : wishpool_target_prop := by
  change (∀ n : ℕ, 2 ≤ n →
    rhoFits (rhoGates n ∅) (n + 1) ∧
      ∀ positions : Finset ℕ, rhoValid n positions →
        ∀ d : ℕ, rhoFits (rhoGates n positions) d → n + 1 ≤ d) ∧
    ∀ n r : ℕ, Odd n → 1 ≤ r → r ≤ (n - 1) / 2 →
      let positions := rhoCentered n r
      rhoValid n positions ∧ positions.card = r ∧ rhoFits (rhoGates n positions) (n + 1)
  constructor
  · intro n hn
    refine ⟨rho_schedule n hn ∅ (by simp) (by simp), ?_⟩
    intro positions _ d hd
    exact rho_lower n hn positions d hd
  · intro n r hn hr hlim
    have hn₂ : 2 ≤ n := by omega
    let f (k : ℕ) := (n + 1) / 2 + 1 - r + 2 * k
    have hf : Function.Injective f := by
      intro a b h
      change (n + 1) / 2 + 1 - r + 2 * a = (n + 1) / 2 + 1 - r + 2 * b at h
      omega
    have hrange : ∀ j ∈ rhoCentered n r, 2 ≤ j ∧ j < n := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      have hkr := Finset.mem_range.mp hk
      omega
    have hspace : ∀ a ∈ rhoCentered n r, ∀ b ∈ rhoCentered n r,
        a ≠ b → a + 1 < b ∨ b + 1 < a := by
      intro a ha b hb hab
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      omega
    refine ⟨fun j hj => ⟨(hrange j hj).1.trans' (by decide), (hrange j hj).2⟩, ?_,
      rho_schedule n hn₂ (rhoCentered n r) hrange hspace⟩
    unfold rhoCentered
    rw [Finset.card_image_of_injective _ hf, Finset.card_range]
