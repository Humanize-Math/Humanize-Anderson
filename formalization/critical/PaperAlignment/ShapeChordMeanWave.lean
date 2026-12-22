import PaperAlignment.ShapeChordMeanPaid
import PaperAlignment.ShapeChordMeanRate

/-! A zeroth-order test of the two oscillatory corrections to the
constant plane wave. Only the quadratic correction needs truncation. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance chordMeanWaveOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "μ" => (P : Measure Z)


open Outer
variable {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Z)}
  {i : Cutoff} {g c d v b H₀ E B R p : ℝ} {Q : KineticMatrix}

def signedRemainder (U : Z → Op) (z : Z) :=
  a.S*((sandwiched a U 0 z).re - (quadratic (U z) (e 0)).re)

theorem signed_wave_cost (hi' : i.ε * ψ.radius < 1 / 2)
    (hc : Checks 0 φ W i a (Real.sqrt a.S) v H₀ b g c)
    (hv : v = waveFactor φ*Real.sqrt (amplitudeSq i a.S g))
    (h₀ : H₀ = (amplitudeSq i a.S g)^2/a.S)
    (hb : b = doubleFactor φ*(amplitudeSq i a.S g)/a.S)
    (hp : 0 ≤ p)
    (hG : ∀ z, SmoothAt (Outer.Modulation.shift (-(0:I))) (a.G z) (Real.sqrt a.S) (400*p^9*a.S))
    (hl : ∀ z, ‖liftOp a z‖ ≤ (400*p^9*a.S)*(p/a.S))
    (hD : 0 ≤ D) (hcut : Paid P (excess (D/i.ε^2) (freeNoise ψ W i g)) R) :
    Paid P (signedRemainder a (freeNoise ψ W i g))
      (signedFieldCost φ ψ i a.S g c D p R) := by
  have hr := Real.sqrt_nonneg a.S
  have hs := a.positive
  have he := residual_test a hc hr (le_refl |c-1|) (by positivity) hG
  have hv' : ShiftTests P (bornWave a φ W i g) 0 (Real.sqrt a.S) v := hc.wave
  have hx := he.add hv'
  simp only [sub_add_cancel,hv,h₀,hb] at hx
  have hs' (z) (u w : H) :
      ⟪freeNoise ψ W i g z u,w⟫_ℂ = ⟪u,freeNoise ψ W i g z w⟫_ℂ := by
    rw [freeNoise,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,torusMultiplication_symmetric _
        (fun x => Complex.conj_eq_iff_im.mpr (ψ.sample_real W i.ε z x))]
  exact (paid_wave_zero a hr (by positivity) (fun z => free_commutes (-0) ψ W i g z)
    hs' hx (jet_test hi' hr) hl hcut).mul hs.le

end Critical.Shield.Method.Vary.Gauge.Shot
end