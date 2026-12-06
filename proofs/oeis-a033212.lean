import OMAStatements.S_oeis_a033212

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a033212.main) := by
  intro h
  have hp : Nat.Prime 919 := by norm_num
  obtain ⟨x, y, he⟩ := (h 919 hp).2.2.1.mp (Or.inr (by decide))
  have hx : x < 31 := by
    by_contra! hn
    have hb := Nat.mul_le_mul hn hn
    nlinarith
  have hy : y < 7 := by
    by_contra! hn
    have hb := Nat.mul_le_mul hn hn
    nlinarith
  have hc : ∀ a : Fin 31, ∀ b : Fin 7,
      a.val ^ 2 + a.val * b.val + 19 * b.val ^ 2 ≠ 919 := by decide
  exact hc ⟨x, hx⟩ ⟨y, hy⟩ he.symm
