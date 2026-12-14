import FixedMass.PhysicalFixedMassV9Main
import FixedMass.PhysicalFixedMassCanonicalNoise
import FixedMass.PhysicalFixedMassIndependentLimitPullback

/-! Quantifier order in v9, Theorem 1.1.  Choose the counterterm once on
the coordinate law of white noise, then transport that same function to
every realization, including the centering and the joint limit. -/

open Filter MeasureTheory PAM4D Set
open scoped FixedMass Topology

namespace FixedMass

local instance fixedMassUniform_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance fixedMassUniform_measurable :
    MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
local instance fixedMassUniform_borel :
    BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
/-- The same deterministic counterterm works for all realizations of
white noise. The exceptional set for inversion may depend on ε. -/
theorem fixed_mass_v9_uniform (φ : UnitTorusMollifier)
    {m strength : ℝ} (hm : 0 < m) (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) :
    ∃ C : ℝ → ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)),
      (∃ (B D c a δ : ℝ) (hD : 0 ≤ D) (hc : 0 < c) (ha : 1 < a),
        physicalTerminalCountertermAtZero P φ W hm hc ha hD B δ strength C) ∧
      (∀ ε ∈ Ioo (0:ℝ) 1, ∀ᵐ p ∂(P : Measure Ω),
        IsDomainInverse (fixedMassOperator m strength ε (C ε) (φ.sample W ε p))
          (fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε p))) ∧
      Tendsto (fixedMassCanonicalObservedNativeLaw P φ W hm strength C) cutoffFilter
        (𝓝 (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength)) := by
  classical
  -- The statement quantifies over realizations. Any one of them supplies
  -- the coordinate probability measure, with no extra existence premise.
  by_cases h : ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : ProbabilityMeasure Ξ),
      Nonempty (WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ξ))
  · obtain ⟨Ξ,inst,Q,⟨V⟩⟩ := h
    obtain ⟨R,U,hUniversal⟩ := exists_fixedMassUniversalNoise Q V
    obtain ⟨C,⟨B,D,c,a,δ,hD,hc,ha,hZero⟩,_,hLimit⟩ :=
      fixed_mass_v9_main R φ U hm hStrength hCrit
    refine ⟨C,?_⟩
    intro Ω _ P W
    obtain ⟨π,hπ,rfl⟩ := hUniversal P W
    refine ⟨⟨B,D,c,a,δ,hD,hc,ha,?_⟩,fun _ hε ↦
      ae_fixedMassCanonical_inverse φ (U.pullback hπ) hm hStrength C hε,?_⟩
    · exact (physicalTerminalCountertermAtZero_whiteNoise_pullback hπ φ U hm hc ha hD B δ strength C).mpr hZero
    · rw [fixedMassCanonicalIndependentLimitNativeLaw_pullback hπ φ U hm strength]
      apply hLimit.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
      exact (fixedMassCanonicalObservedNativeLaw_pullback hπ φ U hm strength C hε).symm
  · refine ⟨0,?_⟩
    intro Ω inst P W
    exact (h ⟨Ω,inst,P,⟨W⟩⟩).elim

end FixedMass
