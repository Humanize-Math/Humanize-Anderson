import PaperAlignment.PowerSigmaComplete
import PaperAlignment.PowerSigmaRaw
import PaperAlignment.PowerSigmaCumulant

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sigmaRawCompareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [HeatRatio]


open Spatial.Quartic

open Board Channel




open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus

def ComparedRaw (h : s.Room w) {t : ℝ} (y : MarkSite s t) (z z' : ℕ → Ω)
    (κ K₀ χ C : ℝ) : Prop :=
  let a := h.contact y.bound y.arc
  let r := Real.exp t
  ∀ (p : Atom) (M : ℝ), 0 ≤ M → dist p.1 p.2 ≤ M*r/8 →
    NoiseReads W z z' p.1 (M*r) →
    ∀ e : ℂ →L[ℝ] ℝ, ‖e‖ ≤ 1 →
      ‖h.markedGradientRatio y.k z a p e - h.markedGradientRatio y.k z' a p e‖ ≤
        C*(w.2.1.2.1*A^χ)*Real.exp (-(κ*M)) + Real.exp (-K₀*A)


theorem compare_raw {x : State} {h : s.Room (-A,x,0)} {y : MarkSite s t}
    {κ δ χ K₀ : ℝ} (hk : 0 < κ) (hd : 0 < δ) (hg : 0 ≤ x.2.1)
    {z z' : ℕ → Ω}
    (h₁ : h.FaceGradientRatio y z κ (x.2.1*A^χ))
    (h₂ : h.FaceGradientRatio y z' κ (x.2.1*A^χ))
    (hc : h.ComparedAtRatio y z z' δ K₀ χ)
    (ha : ∀ u : UnitTorus, ∀ R : ℝ, m.padding φ h.data.i s.grid y.k < R/2 →
      NoiseReads W z z' u R → h.sharedTape y.k z z' u (R/2)) :
    h.ComparedRaw y z z' (min (κ/8) (δ/128)) K₀ χ
      (2*Real.exp (min (κ/8) (δ/128) * rawRadius φ m B)) := by
  let r := Real.exp t
  let c := min (κ/8) (δ/128)
  let d := rawRadius φ m B
  have hc' : 0 < c := by unfold c; positivity
  have hr : 0 < r := Real.exp_pos _
  have hA := s.pos
  have hd' : 0 ≤ d := raw_nonneg _ _ _
  have hh : 1 ≤ Real.exp (c*d) := Real.one_le_exp_iff.mpr (by positivity)
  have he : x.2.1*A^χ ≤ 2*Real.exp (c*d)*(x.2.1*A^χ) :=
    le_mul_of_one_le_left (by positivity) (by linarith only [hh])
  intro p M hM _hdist heq e hE
  let a₀ := h.contact y.bound y.arc
  let D := dist p.1 p.2/r
  have hD : 0 ≤ D := div_nonneg dist_nonneg hr.le
  have hlong : c*M ≤ 2*κ*D+c*d →
      ‖h.markedGradientRatio y.k z a₀ p e - h.markedGradientRatio y.k z' a₀ p e‖ ≤
        2*Real.exp (c*d)*(x.2.1*A^χ)*Real.exp (-(c*M)) + Real.exp (-K₀*A) := by
    intro hm
    have hu := (h₁ p e hE).2.2.1
    have hv := (h₂ p e hE).2.2.1
    refine le_add_of_le_of_nonneg (((norm_sub_le _ _).trans (add_le_add hu hv)).trans ?_)
      (Real.exp_pos _).le
    rw [← two_mul,show 2*Real.exp (c*d)*(x.2.1*A^χ)*Real.exp (-(c*M)) =
      2*(x.2.1*A^χ*(Real.exp (c*d)*Real.exp (-(c*M)))) by ring,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (by positivity)) (by norm_num)
    change -(2*κ)*D ≤ _
    linarith only [hm]
  by_cases hm : M ≤ d
  · exact hlong ((mul_le_mul_of_nonneg_left hm hc'.le).trans
      (le_add_of_nonneg_left (by positivity)))
  by_cases hnear : dist p.1 p.2 ≤ M/2*r/8
  · have hs : h.sharedTape y.k z z' p.1 (M/2*r) := by
      rw [div_mul_eq_mul_div]
      exact ha p.1 (M*r) (raw_padding h y (lt_of_not_ge hm)) heq
    refine (hc p (M/2) (by positivity) hnear hs e hE).trans (add_le_add ?_ le_rfl)
    exact mul_le_mul he (Real.exp_le_exp.mpr (by
      change -(δ/64*(M/2)) ≤ -(c*M)
      linarith only [mul_le_mul_of_nonneg_right (show c ≤ δ/128 from min_le_right _ _) hM]))
      (Real.exp_pos _).le (by positivity)
  apply hlong
  have hh' : M/16 ≤ D := (le_div_iff₀ hr).mpr (by linarith only [hnear])
  linarith only [mul_le_mul_of_nonneg_right (show c ≤ κ/8 from min_le_left _ _) hM,
    mul_le_mul_of_nonneg_left hh' hk.le,mul_nonneg hc'.le hd']

end Room
end Gauge
end Critical.Shield.Method.Vary
end

