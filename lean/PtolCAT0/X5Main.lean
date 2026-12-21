import PtolCAT0.X5
import PtolCAT0.X5Kappa
import PtolCAT0.Dicho56

/-!
# Proposition 4.5(1) and the failure of Theorem 4.6(3) for `s ∈ {5, 6}` (`L`, `κ_P`, `κ_m`)
-/

namespace PtolCAT0

/-- **Proposition 4.5(1)** (`prop:counterex`), the `L`, `κ_P`, `κ_m` parts, witnessed by `X_5`. -/
theorem prop_counterex5_P : stmt_prop_counterex5_P :=
  thm_prop_counterex5_P_of ⟨X5, inferInstance, X5_connected, X5_cliqueFree, X5_degree, X5_tripodL_lt⟩ kappaP_line

/-- **Theorem 4.6** (`thm:dichotomy`): statement (3) fails for `s = 5` (`Λ(X_5)`) and `s = 6` (`J(8,3)`). -/
theorem thm_dichotomy_fail56 : stmt_thm_dichotomy_fail56 := thm_dichotomy_fail56_of' prop_counterex5_P

end PtolCAT0
