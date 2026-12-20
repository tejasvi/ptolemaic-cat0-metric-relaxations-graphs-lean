import PtolCAT0.Spec

/-!
# Lean statements: CAT(0) relaxations (Lemma 1.1, the CAT(0) entries)

`κ(G)` and `κ_{CAT,neg}(G)` (pseudometrics induced by maps into CAT(0) spaces, resp. those of negative type), the
fact that CAT(0) spaces are Ptolemaic ([FLS07], used in Lemma 1.1), and the CAT(0) part of the chain of Lemma 1.1:
`κ_Hilb(G) ≤ κ_{CAT,neg}(G) ≤ κ(G) ≤ κ_P(G)` and `κ_{CAT,neg}(G) ≤ κ_{P,neg}(G)`.
A CAT(0) space is a geodesic metric space satisfying the Bruhat–Tits CN inequality at metric midpoints.
-/

namespace PtolCAT0

/-- Geodesic metric space: any two points are joined by an isometric copy of a segment. -/
def IsGeodesicSpace (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ x y : Y, ∃ c : ℝ → Y, c 0 = x ∧ c (dist x y) = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y), dist (c s) (c t) = |s - t|

/-- The Bruhat–Tits CN inequality at metric midpoints. -/
def CNInequality (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ x y m z : Y, dist x m = dist x y / 2 → dist m y = dist x y / 2 →
    dist z m ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4

/-- A CAT(0) space (not necessarily complete). -/
def IsCAT0 (Y : Type*) [MetricSpace Y] : Prop := IsGeodesicSpace Y ∧ CNInequality Y

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `d` is induced by a map into a CAT(0) space (in `Type`). -/
def IsCAT0Induced (d : V → V → ℝ) : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y), IsCAT0 Y ∧ ∃ f : V → Y, ∀ u v, d u v = dist (f u) (f v)

/-- `κ(G)`: pseudometrics induced by maps into CAT(0) spaces. -/
noncomputable def kappaCAT (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := kappaOf G IsCAT0Induced

/-- `κ_{CAT,neg}(G)`: pseudometrics induced by maps into CAT(0) spaces and of negative type. -/
noncomputable def kappaCATneg (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  kappaOf G fun d => IsCAT0Induced d ∧ IsNegType d

/-- **CAT(0) spaces are Ptolemaic** ([FLS07], used in Lemma 1.1): `d(a,b) d(c,e) ≤ d(a,c) d(b,e) + d(a,e) d(b,c)`. -/
def stmt_cat0_ptolemaic : Prop :=
  ∀ (Y : Type) [MetricSpace Y], IsCAT0 Y → IsPtolemaic (fun x y : Y => dist x y)

/-- **Lemma 1.1** (`lem:hierarchy`), the CAT(0) entries: `κ_Hilb ≤ κ_{CAT,neg} ≤ κ ≤ κ_P` and
`κ_{CAT,neg} ≤ κ_{P,neg}`. -/
def stmt_lem_hierarchy_cat : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    kappaHilb G ≤ kappaCATneg G ∧ kappaCATneg G ≤ kappaCAT G ∧ kappaCAT G ≤ kappaP G ∧
      kappaCATneg G ≤ kappaPneg G

end PtolCAT0
