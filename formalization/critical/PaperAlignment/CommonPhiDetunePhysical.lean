import PaperAlignment.CommonPhiDetuneExit
import PaperAlignment.AnchorMass

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiDetunePhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)

/-- The nonzero bare response localizes the mass to arbitrarily small
fixed fractions of the natural order around the physical contraction,
uniformly with no smallness requirement on the difference of the matrices. -/
theorem T_anchor_detune {r : ℝ} (hr : 1 ≤ r) :
    ∀ F : C(UnitTorus, ℝ),
      ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)) →
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ i : Cutoff, i.length ∈ Set.Icc (n:ℝ) (n+1:ℝ) →
      ∀ Gₐ : KineticMatrix, matrixCube Gₐ (1/128) →
      |i.y*Real.sqrt Gₐ.det/i.length - 1| ≤ 1/4 →
      ∀ G : KineticMatrix, (∀ a b, G a b = G b a) →
      ∀ (hG : matrixCube G (1/8)) (c : ℝ),
      (∃ R : Ω → UnitTorusOperator, ∀ᵐ z ∂(P : Measure Ω),
        IsDomainInverse (matrixHamiltonian W φ i c G hG z) (R z)) ∧
      ∀ R : Ω → UnitTorusOperator,
      (∀ᵐ z ∂(P : Measure Ω), IsDomainInverse (matrixHamiltonian W φ i c G hG z) (R z)) →
      δ ≤ 1 - M P (realEntry R (Outer.testVector F)) →
        |c-1 - (coupling i.strength i.ε)^2 *
          (Outer.physical φ W i G hG).contraction (P : Measure Ω)| <
          (coupling i.strength i.ε)^2/i.ε^2/r := by
  intro F hs δ hδ
  have hf := StayProbe.of_C16 hs (Outer.testVector_ae F)
  obtain ⟨N,hn⟩ := eventually_atTop.mp (Outer.recorded_detune_three φ W hf hδ hr)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N)] with n hn'
  intro i hi Gₐ hₐ hx G hsym hG c
  have hcorr := reference_corridor hₐ hx
  let p := Outer.unrestrictedPoint i c G hsym hG hcorr
  refine ⟨⟨RecordContour.original p φ W,p.original_inverse φ W⟩,?_⟩
  intro R hR hd
  have he : M P (realEntry (RecordContour.original p φ W) (Outer.testVector F)) =
      M P (realEntry R (Outer.testVector F)) := by
    apply integral_congr_ae
    filter_upwards [p.original_inverse φ W,hR] with z hr hi'
    have hq : RecordContour.original p φ W z = R z := hr.unique hi'
    rw [realEntry,hq,realEntry]
  exact hn i.length (hn'.trans hi.1) p (by rwa [he])

end Critical.Shield.Method
