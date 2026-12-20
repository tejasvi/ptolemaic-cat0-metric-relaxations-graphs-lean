import PtolCAT0.TripodL
import PtolCAT0.SDPBound

/-!
# Lemma 1.1 (hierarchy, SDP bound and clique-cover bound), the parts not involving trees, hyperbolic or CAT(0)
spaces (`main.tex` l.85–127)

`MAXCUT(G) ≤ L(G) ≤ κ_Hilb(G) ≤ κ_{P,neg}(G) ≤ κ_P(G) ≤ κ_m(G)`, `κ_{P,neg}(G) ≤ SDP(G)`, and for a decomposition of
`E(G)` into `t` cliques of size `s`, `SDP(G) ≤ s²t/4` and `κ_m(G) ≤ s²t/4`:

* `MAXCUT ≤ L`: `Tripod.maxcut_le_tripodL`; `L ≤ κ_Hilb`: `Tripod.tripodL_le_kappaHilb`;
* `κ_Hilb ≤ κ_{P,neg}`: Euclidean distances are Ptolemaic and of negative type (`NegType.isPtolemaic_dist`,
  `NegType.isNegType_dist`), and `κ` is monotone in the class (`Cap.kappaOf_mono`);
* `κ_{P,neg} ≤ κ_P ≤ κ_m`: monotonicity;
* `κ_{P,neg} ≤ SDP`, `SDP ≤ s²t/4`, `κ_m ≤ s²t/4`: `SDP.kappaPneg_le_sdp`, `SDP.sdp_le`, `SDP.kappaM_le`.
-/

namespace PtolCAT0

theorem kappaHilb_le_kappaPneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    kappaHilb G ≤ kappaPneg G := by
  refine Cap.kappaOf_mono G fun d _ hM => ?_
  obtain ⟨n, f, hf⟩ := hM
  have hd : d = fun u v => dist (f u) (f v) := funext fun u => funext fun v => hf u v
  subst hd
  exact ⟨NegType.isPtolemaic_dist f, NegType.isNegType_dist f⟩

theorem kappaPneg_le_kappaP {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    kappaPneg G ≤ kappaP G :=
  Cap.kappaOf_mono G fun _ _ h => h.1

theorem kappaP_le_kappaM {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    kappaP G ≤ kappaM G :=
  Cap.kappaOf_mono G fun _ _ _ => trivial

/-- **Lemma 1.1** (`lem:hierarchy`), the parts not involving real trees, hyperbolic spaces or CAT(0) spaces. -/
theorem lem_hierarchy_core : stmt_lem_hierarchy_core := by
  intro V _ _ G _
  exact ⟨Tripod.maxcut_le_tripodL G, Tripod.tripodL_le_kappaHilb G, kappaHilb_le_kappaPneg G,
    kappaPneg_le_kappaP G, kappaP_le_kappaM G, SDP.kappaPneg_le_sdp G,
    fun _ _ _ hs _ hK => ⟨SDP.sdp_le G hK, SDP.kappaM_le G hs hK⟩⟩

end PtolCAT0
