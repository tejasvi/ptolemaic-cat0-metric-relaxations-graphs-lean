import PtolCAT0.Spec7

/-!
# Lean statements: Theorem 6.9 (classification of `J(n,3)`), parts (1), (2) and the `n = 8` case of (3)
-/

namespace PtolCAT0

/-- `B(n) = ((n − 2)²/4) C(n, 2)`. -/
noncomputable def bJ3 (n : ℕ) : ℝ := ((n - 2 : ℕ) : ℝ) ^ 2 / 4 * (Nat.choose n 2 : ℝ)

/-- **Theorem 6.9(1)** (`thm:jn3`): `MAXCUT = L = κ_P = SDP = κ_m = 4` on `J(4,3) ≅ K_4` and `= 20` on
`J(5,3) ≅ Λ(K_5)`. -/
def stmt_thm_jn3_small : Prop :=
  (maxcut (johnson 4 3) = 4 ∧ tripodL (johnson 4 3) = 4 ∧ kappaP (johnson 4 3) = 4 ∧ sdp (johnson 4 3) = 4 ∧
    kappaM (johnson 4 3) = 4) ∧
  (maxcut (johnson 5 3) = 20 ∧ tripodL (johnson 5 3) = 20 ∧ kappaP (johnson 5 3) = 20 ∧
    sdp (johnson 5 3) = 20 ∧ kappaM (johnson 5 3) = 20)

/-- **Theorem 6.9(2)**, the parts not involving trees, Hilbert or hyperbolic spaces or `κ`: for `n ∈ {6} ∪ {n ≥ 9}`,
`L(J(n,3)) = κ_P(J(n,3)) = SDP(J(n,3)) = κ_m(J(n,3)) = B(n)`; moreover `MAXCUT(J(n,3)) = B(n)` when `n ≡ 2 (mod 4)`,
and `MAXCUT(J(n,3)) < B(n)` when `n ≡ 0 (mod 4)`, `n ≥ 12`. -/
def stmt_thm_jn3_main : Prop :=
  ∀ n : ℕ, n = 6 ∨ 9 ≤ n →
    tripodL (johnson n 3) = bJ3 n ∧ kappaP (johnson n 3) = bJ3 n ∧ sdp (johnson n 3) = bJ3 n ∧
    kappaM (johnson n 3) = bJ3 n ∧
    (n % 4 = 2 → maxcut (johnson n 3) = bJ3 n) ∧ (n % 4 = 0 → 12 ≤ n → maxcut (johnson n 3) < bJ3 n)

/-- **Theorem 6.9(3)**, the case `n = 8` without trees, Hilbert or hyperbolic spaces or CAT(0) spaces:
`L(J(8,3)) < 252 = κ_P(J(8,3)) = SDP(J(8,3)) = κ_m(J(8,3))`. -/
def stmt_thm_jn3_eight : Prop :=
  tripodL (johnson 8 3) < 252 ∧ kappaP (johnson 8 3) = 252 ∧ sdp (johnson 8 3) = 252 ∧ kappaM (johnson 8 3) = 252

end PtolCAT0
