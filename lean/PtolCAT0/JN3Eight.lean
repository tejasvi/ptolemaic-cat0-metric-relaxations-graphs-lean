import PtolCAT0.Spec9
import PtolCAT0.JohnsonMain
import PtolCAT0.Polytabloid1

/-!
# Theorem 6.9(3), the case `n = 8` (`L`, `κ_P`, `SDP`, `κ_m`)
-/

namespace PtolCAT0

/-- **Theorem 6.9(3)**, `n = 8`: from Theorem 6.5(2) (`L(8,3) = 6 = s`) and Theorem 6.1(1). -/
theorem thm_jn3_eight : stmt_thm_jn3_eight := by
  have hL : lcmL 8 3 = 8 - 3 + 1 := by decide
  obtain ⟨h1, h2, h3⟩ := thm_divisibility_2_LP 8 3 (by norm_num) (by norm_num) (by norm_num) hL
  obtain ⟨-, -, -, -, -, -, -, -, h4, -⟩ := thm_polytabloid_1 8 3 (by norm_num) (by norm_num)
  have hc : ((8 - 3 + 1 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose 8 (3 - 1) : ℝ) = 252 := by
    norm_num [Nat.choose]
  rw [hc] at h1 h2 h3 h4
  exact ⟨h1, h2, h4, h3⟩

end PtolCAT0
