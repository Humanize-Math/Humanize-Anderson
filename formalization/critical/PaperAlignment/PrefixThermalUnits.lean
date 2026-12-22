import PaperAlignment.PrefixThermalInterior
import PaperAlignment.PrefixThermalComplete
import PaperAlignment.PrefixLogPhysical

/-! Convert both estimates into the physical coupling and the integer-scale logarithmic factor. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance thinUnits1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}

variable {R C D M Ψ : ℝ}
local notation "n₀" => a.i.length
local notation "t₀" => a.r.logPoint 0



open Force.Mean.LogBound (firstRate)


def PaperRemainder_σ (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m)
    (j : ℕ) (x C D : ℝ) : Prop :=
  let v := a.i.variance
  let ℓ := x-a.r.logPoint 0
  value_σ a P j x ≤ C*v*logLoss a.i.length ∧
  weight_σ a P j x ≤ D*v*Real.exp (-2*ℓ) + D*v^2*logLoss a.i.length

theorem paper_charges_σ (hn : 10 ≤ a.i.length) (h : Record.Corridor a.i.length a.i)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hv : value_σ a P j x ≤ C*firstRate n₀)
    (hw : weight_σ a P j x ≤ D/n₀*Real.exp (-(x-t₀))^2 + D/n₀*firstRate n₀) :
    PaperRemainder_σ P a j x (C*2^66) (D*2^66) := by
  obtain ⟨hlog,h₀⟩ := floor_charge hn
  have hN := a.i.length_pos
  have hq : n₀⁻¹ ≤ a.i.variance := inv_le_pair h
  have hq₀ := (inv_nonneg.mpr hN.le).trans hq
  have hv' := h₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq
    (by positivity : 0 ≤ (2:ℝ)^66)) hlog)
  have hz : 0 ≤ firstRate n₀ := (inv_nonneg.mpr hN.le).trans (Mean.LogBound.inv_rate (by linarith))
  unfold PaperRemainder_σ
  dsimp only
  constructor
  · exact hv.trans ((mul_le_mul_of_nonneg_left hv' hC).trans_eq (by ring))
  · rw [div_eq_mul_inv] at hw
    refine hw.trans (add_le_add ?_ ?_)
    · have hD₁ : D ≤ D*2^66 := le_mul_of_one_le_right hD (by norm_num)
      rw [show -2*(x-t₀) = 2*(-(x-t₀)) by ring,two_mul,Real.exp_add,sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hD₁ hq (by positivity) (by positivity)) (by positivity)
    · exact (mul_le_mul (mul_le_mul_of_nonneg_left hq hD) hv' hz (by positivity)).trans_eq (by ring)

end MeanPath
end Critical.Shield.Method
