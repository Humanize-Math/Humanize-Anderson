import Critical.JointOffDecision
import Critical.LocalUpperEvents

/-! No form, compressed score, localization constant or gap is
supplied as a separate input at individual physical layers. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {s : Seed.Setup β} (m : Method s)

theorem trials (h : m.Profiles) :
    ∃ K C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ᶠ N in atTop,
    ∀ {L B c : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i)) (d : Kinetic)
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      N ≤ i.length → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      d.D = (matrixKinetic G hG).D → Seed.Principal d →
      ∀ j < r.k, m.Trials i r B c d (matrixHeat G hG) hn j (10*s.δ) K C b := by
  obtain ⟨b,K,hb,hp⟩ := h
  obtain ⟨α,D,hα,hD,hmat⟩ := Decay.matrix_cost
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  have hD' : 0 ≤ max heatCost D := hD.trans (le_max_right _ _)
  obtain ⟨C,c₀,hC,hc₀,hritz⟩ := Decay.ritz_uniform hd hD' hb hα K
  obtain ⟨T,ht⟩ := s.good
  refine ⟨K,C,c₀,hC,hc₀,?_⟩
  filter_upwards [meshes hp s, fits s m.width.B, fits s (2*Real.pi),eventually_ge_atTop T]
    with N hloc hfit hπ hN
  intro L B c i r d G hG hn hi hl hB hc hg hd' j hj
  let a := matrixHeat G hG
  have fit := hfit i hi
  have good := ht N hN i hi
  have gap (k : ℕ) (hk : k ≤ j) (u : Tape j) :
      Screen.Lower a (Screen.form ((m.startAt i r B c d a hn j k).A u))
        (r.t (k+1)) (10*s.δ) :=
    m.replay_gap i r B c d hn j hG fit hg hd' good u (base_clipped i B c d j hl hB hc u)
      k (hk.trans_lt hj)
  have short (k : ℕ) (hk : k ≤ j) : Real.sqrt (r.t (k+1)) ≤ 1 :=
    Real.sqrt_le_one.mpr (r.unit _ (hk.trans_lt hj))
  refine ⟨gap,?_,?_⟩
  · intro k hk y l
    exact (weight_lower (Real.sqrt_pos.mpr (r.pos _)) (short k hk) hb y _).trans
      (hloc r k (hk.trans_lt hj) y l)
  · intro k hk u y R t w H l f hf
    let z := m.startAt i r B c d a hn j k
    have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
    have ht : w^2 = r.t (k+1) := Real.sq_sqrt (r.pos _).le
    have hz : z.ref.D = (matrixKinetic G hG).D :=
      (congrArg Kinetic.D (m.base_ref i r B c d a hn j k)).trans hg
    have hv : Decay.Prepared (z.V u) w (max heatCost D) :=
      Decay.Prepared.mono (m.replay_cost i r B c d a hn j fit good k (hk.trans_lt hj) u)
        (le_max_left _ D)
    have hu : Decay.KernelCost f w α (max heatCost D) := by
      obtain ⟨H',hH',hh⟩ := hf.matrix (G := G) (hG := hG)
      rw [hh]
      intro ψ κ hψ hκ
      exact (hmat hH' hw (short k hk) ((hπ i hi).patch r _ (hk.trans_lt hj)) hψ hκ).mono
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
    have hg' : Screen.Lower f (Screen.form (z.A u)) (w^2) (10*s.δ) := by
      rw [ht]
      exact hf.above.lower (r.pos _) (gap k hk u)
    have hh := hritz hw (short k hk) z u hG hz hv f hu hg' y
      ((m.probes w).p l y) (hloc r k (hk.trans_lt hj) y l) R H
    rw [ht] at hh
    exact hh

def LocalAmounts {N τ n : ℝ} (i : Cutoff) (r : Seed.Mesh s N τ)
    (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ) (M γ : ℝ) : Prop :=
  ∀ k ≤ j, ∀ {u v : Tape j} {x : UnitTorus} {R : ℝ}, 0 ≤ R → matchOn j u v x R →
    |m.amount i r B c d a hn j k u x - m.amount i r B c d a hn j k v x| ≤
      M*Real.exp (-(γ*(R/radius r k)))

theorem physical_decisions (h : m.Profiles) :
    ∃ M γ : ℝ, 0 < M ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {L B c : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i)) (d : Kinetic)
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      N ≤ i.length → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      d.D = (matrixKinetic G hG).D → Seed.Principal d →
      ∀ j < r.k, LocalAmounts m i r B c d (matrixHeat G hG) hn j M γ := by
  obtain ⟨K,C,b,hC,hb,ht⟩ := trials m h
  obtain ⟨M,γ,hM,hγ,hd⟩ := decisions m K (mul_pos (by norm_num : (0:ℝ) < 10) s.pos) hC hb
  refine ⟨M,γ,hM,hγ,?_⟩
  filter_upwards [ht] with N hN
  intro L B c i r d G hG hn hi hl hB hc hg hp j hj
  exact hd i r B c d (matrixHeat G hG) hn j hj (hN i r d hG hn hi hl hB hc hg hp j hj)

end Critical.Shield.Alarm.OffBall.Collar
