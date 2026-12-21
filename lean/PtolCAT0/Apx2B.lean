import PtolCAT0.Apx2A

/-!
# Theorem 5.5(2): the cliques of `G(Φ)` partition its edges

* `loc`: the gadget of a private vertex of `G(Φ)` (clause `r` and a tag: equality gadget, `A_0^{(r)}`, `a_r`, `b_r`, or
  the gadget of `ℓ_{r,j}`), `none` for the base vertices `v_{x_i}`, `v_z`.
* Every clique of a gadget has all its private vertices in that gadget and at most one base vertex
  (`GadClique`); the four vertices of a clause clique are private and lie in four different gadgets
  (`ClauseClique`). The vertex maps of a gadget are injective on the vertices used (`zVert_inj`, `yVert_inj`,
  `litVert_inj`), and two cliques of `A_0` share at most one vertex.
* Hence two distinct cliques share at most one vertex (`inter_le_one`), every clique has four vertices
  (`card_clique`), and the cliques partition the edges of `G(Φ)` (`satK_decomp`).
-/

namespace PtolCAT0

open Finset

namespace Apx2

variable {N m : ℕ} {Φ : Fin m → Fin 3 → Fin N × Bool}

/-- The tag of a private vertex of a clause block outside its literal gadgets: equality gadget `0`, `A_0^{(r)}` `1`,
`a_r` `2`, `b_r` `3`. -/
def cvTag (v : ClauseV) : Fin 4 :=
  (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun k => if k = 0 then 2 else 3) :
    LitV true ⊕ GadgetV ⊕ Fin 2 → Fin 4) v

/-- The gadget of a vertex of `G(Φ)`: `none` for the base vertices, `some (r, inl tag)` for the private vertices of
clause `r` outside its literal gadgets, `some (r, inr j)` for the private vertices of the gadget of `ℓ_{r,j}`. -/
def loc : SatV Φ → Option (Fin m × (Fin 4 ⊕ Fin 3))
  | Sum.inl _ => none
  | Sum.inr (Sum.inl (r, v)) => some (r, Sum.inl (cvTag v))
  | Sum.inr (Sum.inr (Sigma.mk (r, j) _)) => some (r, Sum.inr j)

/-! ### The vertex maps -/

theorem loc_yVert (r : Fin m) (x : GadgetV) : loc (yVert Φ r x) = some (r, Sum.inl 1) := rfl

theorem loc_a (r : Fin m) : loc (abVert Φ r 0) = some (r, Sum.inl 2) := rfl

theorem loc_b (r : Fin m) : loc (abVert Φ r 1) = some (r, Sum.inl 3) := rfl

theorem loc_zVert (r : Fin m) (x : GadgetV) : loc (zVert Φ r x) = none ∨ loc (zVert Φ r x) = some (r, Sum.inl 0) := by
  unfold zVert
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem loc_litVert (r : Fin m) (j : Fin 3) (x : GadgetV) :
    loc (litVert Φ r j x) = none ∨ loc (litVert Φ r j x) = some (r, Sum.inr j) := by
  unfold litVert
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem zVert_none {r : Fin m} {x : GadgetV} (h : loc (zVert Φ r x) = none) :
    zVert Φ r x = Sum.inl (Sum.inr ()) := by
  unfold zVert at h ⊢
  split_ifs at h ⊢
  · exact (Option.some_ne_none _ h).elim
  · rfl

theorem litVert_none {r : Fin m} {j : Fin 3} {x : GadgetV} (h : loc (litVert Φ r j x) = none) :
    litVert Φ r j x = Sum.inl (Sum.inl (Φ r j).1) := by
  unfold litVert at h ⊢
  split_ifs at h ⊢
  · exact (Option.some_ne_none _ h).elim
  · rfl

theorem loc_zVert_priv (r : Fin m) {x : GadgetV} (hx : x ≠ Sum.inl (0, 0) ∧ (true = true → x.isLeft = true)) :
    loc (zVert Φ r x) = some (r, Sum.inl 0) := by
  unfold zVert
  split_ifs with h
  · rfl
  · exact absurd hx h

theorem loc_litVert_priv (r : Fin m) (j : Fin 3) {x : GadgetV}
    (hx : x ≠ Sum.inl (0, 0) ∧ ((Φ r j).2 = true → x.isLeft = true)) :
    loc (litVert Φ r j x) = some (r, Sum.inr j) := by
  unfold litVert
  split_ifs with h
  · rfl
  · exact absurd hx h

theorem litW_ok (s : Bool) : litW s ≠ Sum.inl (0, 0) ∧ (s = true → (litW s).isLeft = true) := by
  cases s <;> decide

theorem loc_w (r : Fin m) (j : Fin 3) : loc (litVert Φ r j (litW (Φ r j).2)) = some (r, Sum.inr j) :=
  loc_litVert_priv r j (litW_ok _)

theorem loc_z (r : Fin m) : loc (zVert Φ r (Sum.inl (0, 1))) = some (r, Sum.inl 0) :=
  loc_zVert_priv r (by decide)

theorem yVert_inj' {r r' : Fin m} {x x' : GadgetV} (h : yVert Φ r x = yVert Φ r' x') : r = r' ∧ x = x' := by
  have h1 := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
  have h2 : (Sum.inr (Sum.inl x) : ClauseV) = Sum.inr (Sum.inl x') := h1.2
  exact ⟨h1.1, Sum.inl.inj (Sum.inr.inj h2)⟩

theorem zVert_inj {r : Fin m} {x x' : GadgetV} (hx : x.isLeft = true) (hx' : x'.isLeft = true)
    (h : zVert Φ r x = zVert Φ r x') : x = x' := by
  unfold zVert at h
  split_ifs at h with h1 h2 h3
  · have h3 := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
    have h4 : (Sum.inl ⟨x, h1⟩ : ClauseV) = Sum.inl ⟨x', h2⟩ := h3.2
    exact congrArg Subtype.val (Sum.inl.inj h4)
  · have e1 : x = Sum.inl (0, 0) := by
      by_contra hne
      exact h1 ⟨hne, fun _ => hx⟩
    have e2 : x' = Sum.inl (0, 0) := by
      by_contra hne
      exact h3 ⟨hne, fun _ => hx'⟩
    rw [e1, e2]

theorem litVert_inj {r : Fin m} {j : Fin 3} {x x' : GadgetV} (hx : (Φ r j).2 = true → x.isLeft = true)
    (hx' : (Φ r j).2 = true → x'.isLeft = true) (h : litVert Φ r j x = litVert Φ r j x') : x = x' := by
  unfold litVert at h
  split_ifs at h with h1 h2 h3
  · have h3 := Sum.inr.inj (Sum.inr.inj h)
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h3).2)
  · have e1 : x = Sum.inl (0, 0) := by
      by_contra hne
      exact h1 ⟨hne, hx⟩
    have e2 : x' = Sum.inl (0, 0) := by
      by_contra hne
      exact h3 ⟨hne, hx'⟩
    rw [e1, e2]

theorem yVert_injective (r : Fin m) : Function.Injective (yVert Φ r) := fun _ _ h => (yVert_inj' h).2

/-! ### Gadget cliques and clause cliques -/

/-- The vertices of `S` lie in the gadget `g` or are base vertices, and `S` has at most one base vertex. -/
def GadClique (S : Finset (SatV Φ)) (g : Fin m × (Fin 4 ⊕ Fin 3)) : Prop :=
  (∀ u ∈ S, loc u = none ∨ loc u = some g) ∧ ∀ u ∈ S, ∀ v ∈ S, loc u = none → loc v = none → u = v

/-- The vertices of `S` are private and lie in pairwise different gadgets. -/
def ClauseClique (S : Finset (SatV Φ)) : Prop :=
  (∀ u ∈ S, loc u ≠ none) ∧ ∀ u ∈ S, ∀ v ∈ S, loc u = loc v → u = v

theorem gad_z (r : Fin m) (p : ZMod 3 × ZMod 3) :
    GadClique (satClique Φ (Sum.inl (r, Sum.inl p))) (r, Sum.inl 0) := by
  refine ⟨fun u hu => ?_, fun u hu v hv hu0 hv0 => ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.mp hu
    exact loc_zVert r x
  · obtain ⟨x, -, rfl⟩ := mem_image.mp hu
    obtain ⟨y, -, rfl⟩ := mem_image.mp hv
    rw [zVert_none hu0, zVert_none hv0]

theorem gad_y (r : Fin m) (q : (ZMod 3 × ZMod 3) ⊕ Unit) :
    GadClique (satClique Φ (Sum.inl (r, Sum.inr (Sum.inl q)))) (r, Sum.inl 1) := by
  refine ⟨fun u hu => ?_, fun u hu v _ hu0 _ => ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.mp hu
    exact Or.inr (loc_yVert r x)
  · obtain ⟨x, -, rfl⟩ := mem_image.mp hu
    exact (Option.some_ne_none _ hu0).elim

theorem gad_lit (r : Fin m) (j : Fin 3) (c : LitC (Φ r j).2) :
    GadClique (satClique Φ (Sum.inr (Sigma.mk (r, j) c))) (r, Sum.inr j) := by
  refine ⟨fun u hu => ?_, fun u hu v hv hu0 hv0 => ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.mp hu
    exact loc_litVert r j x
  · obtain ⟨x, -, rfl⟩ := mem_image.mp hu
    obtain ⟨y, -, rfl⟩ := mem_image.mp hv
    rw [litVert_none hu0, litVert_none hv0]

theorem clause_four {a b c d : SatV Φ} (ha : loc a ≠ none) (hb : loc b ≠ none) (hc : loc c ≠ none)
    (hd : loc d ≠ none) (hab : loc a ≠ loc b) (hac : loc a ≠ loc c) (had : loc a ≠ loc d) (hbc : loc b ≠ loc c)
    (hbd : loc b ≠ loc d) (hcd : loc c ≠ loc d) : ClauseClique ({a, b, c, d} : Finset (SatV Φ)) := by
  refine ⟨fun u hu => ?_, fun u hu v hv h => ?_⟩
  · simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  · simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first
        | rfl
        | exact (hab h).elim | exact (hab h.symm).elim | exact (hac h).elim | exact (hac h.symm).elim
        | exact (had h).elim | exact (had h.symm).elim | exact (hbc h).elim | exact (hbc h.symm).elim
        | exact (hbd h).elim | exact (hbd h.symm).elim | exact (hcd h).elim | exact (hcd h.symm).elim

theorem clique_Q1 (r : Fin m) : satClique Φ (Sum.inl (r, Sum.inr (Sum.inr 0))) =
    {litVert Φ r 0 (litW (Φ r 0).2), litVert Φ r 1 (litW (Φ r 1).2), abVert Φ r 0, yVert Φ r (Sum.inr 0)} := rfl

theorem clique_Q2 (r : Fin m) : satClique Φ (Sum.inl (r, Sum.inr (Sum.inr 1))) =
    {yVert Φ r (Sum.inl (0, 0)), litVert Φ r 2 (litW (Φ r 2).2), abVert Φ r 1, zVert Φ r (Sum.inl (0, 1))} := rfl

theorem clause_Q1 (r : Fin m) : ClauseClique (satClique Φ (Sum.inl (r, Sum.inr (Sum.inr 0)))) := by
  rw [clique_Q1]
  refine clause_four ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [loc_w, loc_a, loc_yVert]

theorem clause_Q2 (r : Fin m) : ClauseClique (satClique Φ (Sum.inl (r, Sum.inr (Sum.inr 1)))) := by
  rw [clique_Q2]
  refine clause_four ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [loc_w, loc_b, loc_z, loc_yVert]

theorem fin2_cases : ∀ k : Fin 2, k = 0 ∨ k = 1 := by
  decide

theorem clause_of (k : Fin 2) (r : Fin m) : ClauseClique (satClique Φ (Sum.inl (r, Sum.inr (Sum.inr k)))) := by
  rcases fin2_cases k with rfl | rfl
  · exact clause_Q1 r
  · exact clause_Q2 r

theorem ne_of_loc {u v : SatV Φ} (h : loc u ≠ loc v) : u ≠ v := fun e => h (congrArg loc e)

/-! ### Intersections -/

theorem diff_gadget {S S' : Finset (SatV Φ)} {g g' : Fin m × (Fin 4 ⊕ Fin 3)} (hS : GadClique S g)
    (hS' : GadClique S' g') (hg : g ≠ g') {u v : SatV Φ} (hu : u ∈ S) (hv : v ∈ S) (hu' : u ∈ S') (hv' : v ∈ S') :
    u = v := by
  have key : ∀ w ∈ S, w ∈ S' → loc w = none := fun w hw hw' => by
    rcases hS.1 w hw with h | h
    · exact h
    · rcases hS'.1 w hw' with h' | h'
      · exact h'
      · rw [h] at h'
        exact (hg (Option.some.inj h')).elim
  exact hS.2 u hu v hv (key u hu hu') (key v hv hv')

theorem clause_gadget {S S' : Finset (SatV Φ)} {g : Fin m × (Fin 4 ⊕ Fin 3)} (hS : ClauseClique S)
    (hS' : GadClique S' g) {u v : SatV Φ} (hu : u ∈ S) (hv : v ∈ S) (hu' : u ∈ S') (hv' : v ∈ S') : u = v := by
  have key : ∀ w ∈ S, w ∈ S' → loc w = some g := fun w hw hw' => by
    rcases hS'.1 w hw' with h | h
    · exact (hS.1 w hw h).elim
    · exact h
  exact hS.2 u hu v hv ((key u hu hu').trans (key v hv hv').symm)

theorem same_gadget (f : GadgetV → SatV Φ) (D : GadgetV → Prop) (hf : ∀ x x', D x → D x' → f x = f x' → x = x')
    {q q' : (ZMod 3 × ZMod 3) ⊕ Unit} (hq : q ≠ q') (hD : ∀ x ∈ gadgetClique q, D x)
    (hD' : ∀ x ∈ gadgetClique q', D x) {u v : SatV Φ} (hu : u ∈ (gadgetClique q).image f)
    (hv : v ∈ (gadgetClique q).image f) (hu' : u ∈ (gadgetClique q').image f) (hv' : v ∈ (gadgetClique q').image f) :
    u = v := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  obtain ⟨x', hx', e1⟩ := mem_image.mp hu'
  obtain ⟨y', hy', e2⟩ := mem_image.mp hv'
  have h1 := hf x' x (hD' x' hx') (hD x hx) e1
  have h2 := hf y' y (hD' y' hy') (hD y hy) e2
  subst h1 h2
  rw [gc_eq_of_mem hq hx hy hx' hy']

theorem lit_dom {s : Bool} (c : LitC s) : ∀ x ∈ gadgetClique c.1, s = true → x.isLeft = true := by
  intro x hx hs
  obtain ⟨q, hq⟩ := c
  obtain ⟨p, rfl⟩ : ∃ p, q = Sum.inl p := by
    cases q with
    | inl p => exact ⟨p, rfl⟩
    | inr u => exact absurd (hq hs) (by simp)
  exact gc_isLeft p x hx

theorem mem_clause {r : Fin m} {k : Fin 2} {u : SatV Φ} (hu : u ∈ satClique Φ (Sum.inl (r, Sum.inr (Sum.inr k)))) :
    ∃ t, loc u = some (r, t) := by
  rcases fin2_cases k with rfl | rfl
  · rw [clique_Q1] at hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    exacts [⟨_, loc_w r 0⟩, ⟨_, loc_w r 1⟩, ⟨_, loc_a r⟩, ⟨_, loc_yVert r _⟩]
  · rw [clique_Q2] at hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    exacts [⟨_, loc_yVert r _⟩, ⟨_, loc_w r 2⟩, ⟨_, loc_b r⟩, ⟨_, loc_z r⟩]

theorem clause_clause {r r' : Fin m} {k k' : Fin 2} (h : (r, k) ≠ (r', k')) {u : SatV Φ}
    (hu : u ∈ satClique Φ (Sum.inl (r, Sum.inr (Sum.inr k))))
    (hu' : u ∈ satClique Φ (Sum.inl (r', Sum.inr (Sum.inr k')))) : False := by
  obtain ⟨t, ht⟩ := mem_clause hu
  obtain ⟨t', ht'⟩ := mem_clause hu'
  rw [ht] at ht'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht')
  have hk : k ≠ k' := fun hkk => h (by rw [hkk])
  rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases k' with rfl | rfl
  · exact hk rfl
  · rw [clique_Q1] at hu
    rw [clique_Q2] at hu'
    simp only [mem_insert, mem_singleton] at hu hu'
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hu' with e | e | e | e <;>
      first
        | exact absurd (yVert_inj' e).2 (by decide)
        | exact absurd (congrArg loc e) (by simp [loc_w, loc_a, loc_b, loc_z, loc_yVert])
  · rw [clique_Q2] at hu
    rw [clique_Q1] at hu'
    simp only [mem_insert, mem_singleton] at hu hu'
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hu' with e | e | e | e <;>
      first
        | exact absurd (yVert_inj' e).2 (by decide)
        | exact absurd (congrArg loc e) (by simp [loc_w, loc_a, loc_b, loc_z, loc_yVert])
  · exact hk rfl

/-- **Two distinct cliques share at most one vertex.** -/
theorem inter_le_one {c c' : SatC Φ} (hc : c ≠ c') {u v : SatV Φ} (hu : u ∈ satClique Φ c)
    (hv : v ∈ satClique Φ c) (hu' : u ∈ satClique Φ c') (hv' : v ∈ satClique Φ c') : u = v := by
  rcases c with ⟨r, p | q | k⟩ | ⟨⟨r, j⟩, cc⟩ <;> rcases c' with ⟨r', p' | q' | k'⟩ | ⟨⟨r', j'⟩, cc'⟩
  -- equality gadget, equality gadget
  · by_cases hr : r = r'
    · subst hr
      have hp : (Sum.inl p : (ZMod 3 × ZMod 3) ⊕ Unit) ≠ Sum.inl p' := fun e => hc (by rw [Sum.inl.inj e])
      exact same_gadget (zVert Φ r) (fun x => x.isLeft = true) (fun x x' hx hx' e => zVert_inj hx hx' e) hp
        (gc_isLeft p) (gc_isLeft p') hu hv hu' hv'
    · exact diff_gadget (gad_z r p) (gad_z r' p') (fun e => hr (Prod.mk.inj e).1) hu hv hu' hv'
  · exact diff_gadget (gad_z r p) (gad_y r' q') (by simp) hu hv hu' hv'
  · exact clause_gadget (clause_of k' r') (gad_z r p) hu' hv' hu hv
  · exact diff_gadget (gad_z r p) (gad_lit r' j' cc') (by simp) hu hv hu' hv'
  -- `A_0^{(r)}`
  · exact diff_gadget (gad_y r q) (gad_z r' p') (by simp) hu hv hu' hv'
  · by_cases hr : r = r'
    · subst hr
      have hq : q ≠ q' := fun e => hc (by rw [e])
      exact same_gadget (yVert Φ r) (fun _ => True) (fun x x' _ _ e => yVert_injective r e) hq
        (fun _ _ => trivial) (fun _ _ => trivial) hu hv hu' hv'
    · exact diff_gadget (gad_y r q) (gad_y r' q') (fun e => hr (Prod.mk.inj e).1) hu hv hu' hv'
  · exact clause_gadget (clause_of k' r') (gad_y r q) hu' hv' hu hv
  · exact diff_gadget (gad_y r q) (gad_lit r' j' cc') (by simp) hu hv hu' hv'
  -- clause cliques
  · exact clause_gadget (clause_of k r) (gad_z r' p') hu hv hu' hv'
  · exact clause_gadget (clause_of k r) (gad_y r' q') hu hv hu' hv'
  · exact (clause_clause (fun e => hc (by rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])) hu hu').elim
  · exact clause_gadget (clause_of k r) (gad_lit r' j' cc') hu hv hu' hv'
  -- literal gadgets
  · exact diff_gadget (gad_lit r j cc) (gad_z r' p') (by simp) hu hv hu' hv'
  · exact diff_gadget (gad_lit r j cc) (gad_y r' q') (by simp) hu hv hu' hv'
  · exact clause_gadget (clause_of k' r') (gad_lit r j cc) hu' hv' hu hv
  · by_cases hrj : (r, j) = (r', j')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrj
      have hq : cc.1 ≠ cc'.1 := fun e => hc (by rw [Subtype.ext e])
      exact same_gadget (litVert Φ r j) (fun x => (Φ r j).2 = true → x.isLeft = true)
        (fun x x' hx hx' e => litVert_inj hx hx' e) hq (lit_dom cc) (lit_dom cc') hu hv hu' hv'
    · exact diff_gadget (gad_lit r j cc) (gad_lit r' j' cc') (fun e => hrj (by
        rw [(Prod.mk.inj e).1, Sum.inr.inj (Prod.mk.inj e).2])) hu hv hu' hv'

theorem card_clique (c : SatC Φ) : (satClique Φ c).card = 4 := by
  rcases c with ⟨r, p | q | k⟩ | ⟨⟨r, j⟩, cc⟩
  · show ((gadgetClique (Sum.inl p)).image (zVert Φ r)).card = 4
    rw [card_image_of_injOn (fun x hx x' hx' e => zVert_inj (gc_isLeft p x hx) (gc_isLeft p x' hx') e),
      Apx.card_gadgetClique]
  · show ((gadgetClique q).image (yVert Φ r)).card = 4
    rw [card_image_of_injective _ (yVert_injective r), Apx.card_gadgetClique]
  · rcases fin2_cases k with rfl | rfl
    · rw [clique_Q1]
      exact card_four (ne_of_loc (by simp [loc_w])) (ne_of_loc (by simp [loc_w, loc_a]))
        (ne_of_loc (by simp [loc_w, loc_yVert])) (ne_of_loc (by simp [loc_w, loc_a]))
        (ne_of_loc (by simp [loc_w, loc_yVert])) (ne_of_loc (by simp [loc_a, loc_yVert]))
    · rw [clique_Q2]
      exact card_four (ne_of_loc (by simp [loc_w, loc_yVert])) (ne_of_loc (by simp [loc_b, loc_yVert]))
        (ne_of_loc (by simp [loc_z, loc_yVert])) (ne_of_loc (by simp [loc_w, loc_b]))
        (ne_of_loc (by simp [loc_w, loc_z])) (ne_of_loc (by simp [loc_b, loc_z]))
  · show ((gadgetClique cc.1).image (litVert Φ r j)).card = 4
    rw [card_image_of_injOn (fun x hx x' hx' e => litVert_inj (lit_dom cc x hx) (lit_dom cc x' hx') e),
      Apx.card_gadgetClique]

theorem adj_iff {u v : SatV Φ} : (satGraph Φ).Adj u v ↔ u ≠ v ∧ ∃ c, u ∈ satClique Φ c ∧ v ∈ satClique Φ c :=
  Iff.rfl

/-- **The cliques of `G(Φ)` partition its edges.** -/
theorem satK_decomp (Φ : Fin m → Fin 3 → Fin N × Bool) : IsCliqueDecomp (satGraph Φ) 4 (satT Φ) (satK Φ) := by
  refine ⟨fun a => ⟨card_clique _, fun u hu v hv huv => adj_iff.mpr ⟨huv, _, hu, hv⟩⟩, fun u v huv => ?_⟩
  obtain ⟨hne, c, hu, hv⟩ := adj_iff.mp huv
  refine ⟨Fintype.equivFin (SatC Φ) c, ?_, fun a ha => ?_⟩
  · show u ∈ satClique Φ ((Fintype.equivFin (SatC Φ)).symm (Fintype.equivFin (SatC Φ) c)) ∧
      v ∈ satClique Φ ((Fintype.equivFin (SatC Φ)).symm (Fintype.equivFin (SatC Φ) c))
    rw [Equiv.symm_apply_apply]
    exact ⟨hu, hv⟩
  · by_contra hac
    have hc : (Fintype.equivFin (SatC Φ)).symm a ≠ c := fun e => hac (by
      rw [← e]
      exact ((Fintype.equivFin (SatC Φ)).apply_symm_apply a).symm)
    exact hne (inter_le_one hc ha.1 ha.2 hu hv)

end Apx2

end PtolCAT0
