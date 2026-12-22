import Critical.SamplingAverages
import PaperAlignment.ShapeSupplyMargin
import PaperAlignment.ShapeSupplyRisk
import PaperAlignment.ShapeSupplyLayers

/-! Choose the clipping threshold and then the grid threshold, both before
the segment point is specified. The probability loss of the half-threshold
test is paid in the product space of the original field. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance instShapeSupplyAverages : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup)
open TwoLoop.Return.FinitePart Set

theorem segment_averages :
    ∀ᶠ B in atTop, ∀ {β L : ℝ} {q : Plan β} (m : Method q.setup), 0 ≤ L →
      m.ReadyBasis (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B →
    ∀ᶠ N in atTop, ∀ {t : ℝ} (hh : t ∈ Icc (0:ℝ) 1), ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      Record.Corridor i.length i →
      ∀ (c : ℝ) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      |c-1| ≤ L/i.ε^2 → Principal (matrixKinetic G hG) →
      EarlierAverages W (segment φ ψ t hh) m L B N i c hG := by
  obtain ⟨B₀,h₀⟩ := eventually_atTop.mp (segment_rare φ ψ W (by norm_num : (0:ℝ) < 180))
  filter_upwards [eventually_ge_atTop (2*B₀),eventually_ge_atTop (1:ℝ)] with B hB hb'
  intro β L q m hl basis
  have hb := zero_lt_one.trans_le hb'
  obtain ⟨T,hT⟩ := h₀ (B/2) (by linarith only [hB])
  filter_upwards [m.segment_certificates W φ ψ hl hb basis,m.supply_margin W hl hb,
    m.supply_good_five W hl hb,micro_cost hl hb q.setup.bound,eventually_ge_atTop T,eventually_ge_atTop (1:ℝ)] with
    N h₁ h₀' h₂ h₃ h₄ h₅
  intro t hh i hi hu hs c G hG hm hk hn r b a f j hj l z
  have hN := zero_lt_one.trans_le h₅
  exact h₂ (segment φ ψ t hh) i hi hu (h₃ i hu) hn r j hj c
    (matrixKinetic G hG) hG hm rfl hk (mul_pos q.spread hN) (q.A_pos h₅ (r.pos _)).le
    (h₀' (segment φ ψ t hh) i hi hu
      ((hT i (h₄.trans hi) hs.strength hh).trans (Real.exp_le_exp.mpr (by linarith only [hi])))
      hn r j hj c (matrixKinetic G hG) _
      _ _ _ (h₁ hh i hi hu hs hn r j hj c hG hm hk))

end Critical.Shield.Method
end
