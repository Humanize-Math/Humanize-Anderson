import PaperAlignment.CollarActual
import Critical.CollarPrepared
import Critical.CollarDirection

/-! The operator-valued damping average at a good sample.
The decay, support and commutator estimates have been discharged. -/
noncomputable section
namespace Critical.Collar.Units
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage General
open ShortTest.ShortAt (cellProject)
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] (b b' c : Sample Z) (ω : Z)
  {q : Radius} {E : Set UnitTorus} {k D t σ r g x : ℝ} {P W : UnitTorusOperator}

theorem averaged_at_ready (p : ℕ) (M D δ : ℝ) (hd : 0 < δ) (hD : 0 ≤ D) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-2*n) ≤ w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ r : ℝ, w^2 ≤ r → r ≤ 1 →
      ∀ {σ g h : ℝ}, Real.exp (-n) ≤ σ → 0 < g → g ≤ 1 → 0 < h → h ≤ 1 →
      h*g*δ⁻¹ ≤ 1/8 → h⁻¹ ≤ n^p → g⁻¹ ≤ n^p →
      ∀ (b : Sample Z) (ω : Z) (z : UnitTorus) {G : KineticMatrix}
        (hG : matrixCube G (1/8)), Ready hG b ω w D δ →
      ∀ {P : UnitTorusOperator} {q : Radius} {E : Set UnitTorus},
      E ⊆ Metric.closedBall z (M*n*w) → Plateau P q E →
      ∀ W, Dissipative W σ →
      h⁻¹*(∫ x in Set.Icc (0:ℝ) h, ‖localQ b ω P g (w^2) r W x‖) ≤
          avgConstant δ * n^(49+p+p) * (1 + ‖W‖ / σ) := by
  obtain ⟨κ,hκ,hk⟩ := Decay.uniform hd hD
  filter_upwards [averaged (Ω:=Z) p M δ κ hd hκ] with n hn
  intro w hl hu hπ r hr hr' σ g h hσ hg hg' hh hh' ha hb hc b ω z G hG hready P q E hE hp W hW
  exact hn w hl hu r hr hr' hσ hg hg' hh hh' ha hb hc b ω Screen.iso (hp.restricts hE) hready.gap
    (hk ((Real.exp_pos _).trans_le hl) hu hπ b ω hG hready.kinetic hready.bounded z) W hW

#print axioms averaged_at_ready
end Critical.Collar.Units
