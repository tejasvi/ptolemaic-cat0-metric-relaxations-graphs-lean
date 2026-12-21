import PtolCAT0.Jn3Case1

/-!
# Theorem 6.9(2) for `J(n,3)`, `n ∈ {6} ∪ {n ≥ 9}`, from the colourings of Cases 3 and 4

Cases 1 (`n = 3q`, `jn3_profile_case1`) and 2 (`n = 4k + 2`, `jn3_profile_case2`, `jn3_maxcut_case2`) together
with Case 3 (`n ≥ 11` odd, `3 ∤ n`) and Case 4 (`n ≥ 16`, `4 ∣ n`, `3 ∤ n`) cover every `n ∈ {6} ∪ {n ≥ 9}`
(`thm_jn3_main_of'`).
-/

namespace PtolCAT0

/-- **Theorem 6.9(2)** (`thm:jn3`), given constant balanced profiles for Cases 3 and 4. -/
theorem thm_jn3_main_of
    (h3 : ∀ n : ℕ, 11 ≤ n → n % 2 = 1 → n % 3 ≠ 0 →
      ∃ π : {T : Finset (Fin n) // T.card = 3} → Fin 3, ∃ m : Fin 3 → ℕ,
        (∀ c, m c ≤ (n - 2) / 2) ∧ JohnsonProfile n 3 π m)
    (h4 : ∀ n : ℕ, 16 ≤ n → n % 4 = 0 → n % 3 ≠ 0 →
      ∃ π : {T : Finset (Fin n) // T.card = 3} → Fin 3, ∃ m : Fin 3 → ℕ,
        (∀ c, m c ≤ (n - 2) / 2) ∧ JohnsonProfile n 3 π m) :
    stmt_thm_jn3_main :=
  thm_jn3_main_of' jn3_profile_case1 jn3_profile_case2 jn3_maxcut_case2 h3
    fun m hm h3m => h4 (4 * m) (by omega) (by omega) (by omega)

end PtolCAT0
