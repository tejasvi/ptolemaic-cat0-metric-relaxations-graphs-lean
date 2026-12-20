import PtolCAT0.Spec5

/-!
# Lemma 6.8 (odd–even difference decomposition)

Represent the odd integer `2x + 1` by the vertex `x ∈ {0, …, m − 1}`. For `j ∈ {1, …, m}` we choose an edge
`x_j < y_j` such that `{2x_j + 1, 2y_j + 1, 2j}` satisfies `(2x_j + 1) + 2j = 2y_j + 1` (difference),
`(2x_j + 1) + (2y_j + 1) = 2j` (sum, for `j = m`) or `(2x_j + 1) + (2y_j + 1) + 2j = 4m` (wrap). With
`mid = ⌊(m − 1)/2⌋`, `j_rep = ⌊m/2⌋ + [⌊m/2⌋ ≢ m − 1 (mod 2)]` and `t_flip = (m − 1 − j_rep)/2`:

* `j = m`: the edge `(t_flip, m − 1 − t_flip)` (sum);
* `j = j_rep`: the edge `(mid, m − 1)` (difference if `j_rep = ⌊m/2⌋`, wrap otherwise);
* other `j ≡ m − 1 (mod 2)`: the edge `(t, m − 1 − t)`, `t = (m − 1 − j)/2` (difference);
* other `j ≡ m (mod 2)`: the edge `(t, m − 2 − t)`, `t = (m − 2 − j)/2` (difference).

These are the paper's tagged edge families 1–3. Every vertex `v` lies on exactly the two edges with labels
`g₁(v) ≠ g₂(v)` given by explicit formulas. The arithmetic is carried out in `ℤ`; each triple is sorted by
`min`/`max` and converted to `ℕ`.
-/

namespace PtolCAT0

namespace OddEven

/-- `mid = ⌊(m − 1)/2⌋`. -/
def mid (m : ℤ) : ℤ := (m - 1) / 2

/-- `j_rep`: the label of the edge `(mid, m − 1)`. -/
def jrep (m : ℤ) : ℤ := m / 2 + (m / 2 + m + 1) % 2

/-- `t_flip = (m − 1 − j_rep)/2`. -/
def tflip (m : ℤ) : ℤ := (m - 1 - jrep m) / 2

/-- The smaller end `x_j` of the edge labelled `j`. -/
def ex (m j : ℤ) : ℤ :=
  if j = m then tflip m
  else if j = jrep m then mid m
  else if (m - 1 - j) % 2 = 0 then (m - 1 - j) / 2
  else (m - 2 - j) / 2

/-- The larger end `y_j` of the edge labelled `j`. -/
def ey (m j : ℤ) : ℤ :=
  if j = m then m - 1 - tflip m
  else if j = jrep m then m - 1
  else if (m - 1 - j) % 2 = 0 then m - 1 - (m - 1 - j) / 2
  else m - 2 - (m - 2 - j) / 2

/-- The label of the edge `(t, m − 1 − t)` through `v`, `t = min(v, m − 1 − v)`. -/
def L1 (m v : ℤ) : ℤ :=
  if min v (m - 1 - v) = tflip m then m else m - 1 - 2 * min v (m - 1 - v)

/-- The label of the edge `(t, m − 2 − t)` through `v`, `t = min(v, m − 2 − v)`. -/
def L2 (m v : ℤ) : ℤ := m - 2 - 2 * min v (m - 2 - v)

/-- The first label at `v`. -/
def g1 (m v : ℤ) : ℤ := if v = mid m ∧ m % 2 = 1 then L2 m v else L1 m v

/-- The second label at `v`. -/
def g2 (m v : ℤ) : ℤ := if v = m - 1 ∨ v = mid m then jrep m else L2 m v

theorem basics {m : ℤ} (_hm : 3 ≤ m) :
    jrep m + 2 * tflip m = m - 1 ∧ (2 * mid m + 1 = m ∨ 2 * mid m + 2 = m) ∧
      (jrep m = m - 1 - mid m ∨ jrep m = m - mid m) := by
  unfold tflip jrep mid
  omega

theorem ex_lt_ey {m j : ℤ} (hm : 3 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    0 ≤ ex m j ∧ ex m j < ey m j ∧ ey m j ≤ m - 1 := by
  obtain ⟨hJT, hMd, hJ⟩ := basics hm
  unfold ex ey
  generalize jrep m = J at *
  generalize tflip m = T at *
  generalize mid m = Md at *
  split_ifs <;> omega

theorem rel {m j : ℤ} (hm : 3 ≤ m) (_hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (2 * ex m j + 1) + 2 * j = 2 * ey m j + 1 ∨ (2 * ex m j + 1) + (2 * ey m j + 1) = 2 * j ∨
      (2 * ex m j + 1) + (2 * ey m j + 1) + 2 * j = 4 * m := by
  obtain ⟨hJT, hMd, hJ⟩ := basics hm
  unfold ex ey
  generalize jrep m = J at *
  generalize tflip m = T at *
  generalize mid m = Md at *
  split_ifs <;> omega

theorem vert_mp {m j v : ℤ} (hm : 3 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) (hv0 : 0 ≤ v) (hv : v < m)
    (h : ex m j = v ∨ ey m j = v) : j = g1 m v ∨ j = g2 m v := by
  obtain ⟨hJT, hMd, hJ⟩ := basics hm
  unfold ex ey at h
  unfold g1 g2 L1 L2
  generalize jrep m = J at *
  generalize tflip m = T at *
  generalize mid m = Md at *
  split_ifs at h ⊢ <;> omega

theorem vert_mpr {m j v : ℤ} (hm : 3 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) (hv0 : 0 ≤ v) (hv : v < m)
    (h : j = g1 m v ∨ j = g2 m v) : ex m j = v ∨ ey m j = v := by
  obtain ⟨hJT, hMd, hJ⟩ := basics hm
  unfold g1 g2 L1 L2 at h
  unfold ex ey
  generalize jrep m = J at *
  generalize tflip m = T at *
  generalize mid m = Md at *
  split_ifs at h ⊢ <;> omega

theorem g_spec {m v : ℤ} (hm : 3 ≤ m) (hv0 : 0 ≤ v) (hv : v < m) :
    g1 m v ≠ g2 m v ∧ 1 ≤ g1 m v ∧ g1 m v ≤ m ∧ 1 ≤ g2 m v ∧ g2 m v ≤ m := by
  obtain ⟨hJT, hMd, hJ⟩ := basics hm
  unfold g1 g2 L1 L2
  generalize jrep m = J at *
  generalize tflip m = T at *
  generalize mid m = Md at *
  split_ifs <;> omega

/-- The first odd entry of the triple labelled `j`. -/
def P (m j : ℤ) : ℤ := 2 * ex m j + 1

/-- The second odd entry. -/
def Q (m j : ℤ) : ℤ := 2 * ey m j + 1

/-- The smallest entry. -/
def A (m j : ℤ) : ℤ := min (min (P m j) (Q m j)) (2 * j)

/-- The largest entry. -/
def C (m j : ℤ) : ℤ := max (max (P m j) (Q m j)) (2 * j)

/-- The middle entry. -/
def B (m j : ℤ) : ℤ := P m j + Q m j + 2 * j - A m j - C m j

theorem triple_spec {m j : ℤ} (hm : 3 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    1 ≤ A m j ∧ A m j < B m j ∧ B m j < C m j ∧ C m j ≤ 2 * m ∧
      (A m j + B m j = C m j ∨ A m j + B m j + C m j = 4 * m) ∧
      ∀ w, (A m j = w ∨ B m j = w ∨ C m j = w) ↔ (P m j = w ∨ Q m j = w ∨ 2 * j = w) := by
  have h1 := ex_lt_ey hm hj1 hjm
  have h2 := rel hm hj1 hjm
  unfold B A C P Q
  generalize ex m j = X at *
  generalize ey m j = Y at *
  refine ⟨by omega, by omega, by omega, by omega, by omega, fun w => ?_⟩
  constructor <;> intro h <;> omega

theorem countP_odd {m j : ℤ} (hm : 3 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    [(A m j).toNat, (B m j).toNat, (C m j).toNat].countP (fun t => t % 2 = 1) = 2 := by
  have h1 := ex_lt_ey hm hj1 hjm
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
  unfold B A C P Q
  generalize ex m j = X at *
  generalize ey m j = Y at *
  split_ifs <;> omega

end OddEven

open OddEven

/-- **Lemma 6.8** (odd–even difference decomposition). -/
theorem lem_oddeven : stmt_lem_oddeven := by
  intro m hm
  have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hj : ∀ j : Fin m, (1 : ℤ) ≤ (j.val : ℤ) + 1 ∧ (j.val : ℤ) + 1 ≤ m := fun j => by
    have := j.isLt
    omega
  refine ⟨fun j => (A m ((j.val : ℤ) + 1)).toNat, fun j => (B m ((j.val : ℤ) + 1)).toNat,
    fun j => (C m ((j.val : ℤ) + 1)).toNat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hA, hB, hC⟩ := h
    obtain ⟨ai, bi, ci, -, -, si⟩ := triple_spec hm' (hj i).1 (hj i).2
    obtain ⟨aj, bj, cj, -, -, sj⟩ := triple_spec hm' (hj j).1 (hj j).2
    have eA : A m ((i.val : ℤ) + 1) = A m ((j.val : ℤ) + 1) := by omega
    have eB : B m ((i.val : ℤ) + 1) = B m ((j.val : ℤ) + 1) := by omega
    have eC : C m ((i.val : ℤ) + 1) = C m ((j.val : ℤ) + 1) := by omega
    have hmem := (si (2 * ((i.val : ℤ) + 1))).mpr (Or.inr (Or.inr rfl))
    rw [eA, eB, eC, sj] at hmem
    unfold P Q at hmem
    exact Fin.ext (by omega)
  · intro j
    dsimp only
    obtain ⟨h1, h2, h3, h4, -, -⟩ := triple_spec hm' (hj j).1 (hj j).2
    refine ⟨by omega, by omega, by omega, by omega⟩
  · intro j
    dsimp only
    refine ⟨?_, countP_odd hm' (hj j).1 (hj j).2⟩
    obtain ⟨h1, h2, h3, -, -, s⟩ := triple_spec hm' (hj j).1 (hj j).2
    have := (s (2 * ((j.val : ℤ) + 1))).mpr (Or.inr (Or.inr rfl))
    omega
  · intro j
    dsimp only
    obtain ⟨h1, h2, h3, -, h5, -⟩ := triple_spec hm' (hj j).1 (hj j).2
    omega
  · intro x hx
    dsimp only
    have hx0 : (0 : ℤ) ≤ (x : ℤ) := by omega
    have hx' : (x : ℤ) < m := by exact_mod_cast hx
    obtain ⟨hne, g11, g12, g21, g22⟩ := g_spec hm' hx0 hx'
    refine Finset.card_eq_two.mpr ⟨⟨(g1 m x - 1).toNat, by omega⟩, ⟨(g2 m x - 1).toNat, by omega⟩,
      fun h => hne (by have := congrArg Fin.val h; simp only at this; omega), ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨h1, h2, h3, -, -, s⟩ := triple_spec hm' (hj j).1 (hj j).2
    have hs := s (2 * (x : ℤ) + 1)
    have hmp := vert_mp (m := m) (j := (j.val : ℤ) + 1) (v := x) hm' (hj j).1 (hj j).2 hx0 hx'
    have hmpr := vert_mpr (m := m) (j := (j.val : ℤ) + 1) (v := x) hm' (hj j).1 (hj j).2 hx0 hx'
    unfold P Q at hs
    rw [Fin.ext_iff, Fin.ext_iff]
    simp only
    constructor
    · intro h
      have h' : A m ((j.val : ℤ) + 1) = 2 * (x : ℤ) + 1 ∨ B m ((j.val : ℤ) + 1) = 2 * (x : ℤ) + 1 ∨
          C m ((j.val : ℤ) + 1) = 2 * (x : ℤ) + 1 := by omega
      have := hmp (by omega)
      omega
    · intro h
      have := hmpr (by omega)
      have h' := hs.mpr (by omega)
      omega
  · intro i
    dsimp only
    refine Finset.card_eq_one.mpr ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    obtain ⟨h1, h2, h3, -, -, s⟩ := triple_spec hm' (hj j).1 (hj j).2
    have hs := s (2 * ((i.val : ℤ) + 1))
    unfold P Q at hs
    rw [Fin.ext_iff]
    constructor
    · intro h
      have h' : A m ((j.val : ℤ) + 1) = 2 * ((i.val : ℤ) + 1) ∨ B m ((j.val : ℤ) + 1) = 2 * ((i.val : ℤ) + 1) ∨
          C m ((j.val : ℤ) + 1) = 2 * ((i.val : ℤ) + 1) := by omega
      have := hs.mp h'
      omega
    · intro h
      have h' := hs.mpr (Or.inr (Or.inr (by rw [h])))
      omega

end PtolCAT0
