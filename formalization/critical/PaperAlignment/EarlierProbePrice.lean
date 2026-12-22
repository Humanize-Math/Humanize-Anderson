import PaperAlignment.EarlierProbeEstimate

/-! A common polynomial price for the graph and compression terms at every microscopic level. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierProbePriceUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2000000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {G : ℝ}



def earlierJetCoeff (q : Plan β) (K C : ℝ) :=
  8*(K+(q.setup.potential+1)*C) + (8*(10*q.setup.δ+q.setup.potential)+128)

theorem earlier_jet_coeff_nn (q : Plan β) {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) :
    0 ≤ earlierJetCoeff q K C := by
  have hp := q.setup.bound
  have hd := q.setup.pos
  unfold earlierJetCoeff
  positivity

theorem earlier_jet_coeff (hj : j < s.grid.k) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (v : Input) (V V' : Op) {Q Z : ℝ} (hq : ‖kinetic v.2.1‖ ≤ Q)
    (hx : ‖V‖+‖V'‖ ≤ Q*Z) :
    let B₀ := (earlierJetCoeff q K C/s.startTime + (1+C)*Z)*Q
    earlierSlopePrice s j v V V' K C ≤ B₀*τ ∧
      earlierFormFee s j v V ≤ B₀ ∧ earlierFormFee s j v V' ≤ B₀ := by
  intro B₀
  have ht := s.grid.pos (j+1)
  have he := s.startTime_pos
  have hs : s.startTime ≤ τ := s.grid.first _ hj
  have hp := q.setup.bound
  have hd := q.setup.pos
  have hQ := (norm_nonneg _).trans hq
  have hZ := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hx
  let c₁ := 8*(K+(q.setup.potential+1)*C)
  let c₂ := 8*(10*q.setup.δ+q.setup.potential)+128
  have hc₁ : 0 ≤ c₁ := by unfold c₁; positivity
  have hc₂ : 0 ≤ c₂ := by unfold c₂; positivity
  have h₁ : c₁ ≤ earlierJetCoeff q K C := le_add_of_nonneg_right hc₂
  have h₂ : c₂ ≤ earlierJetCoeff q K C := le_add_of_nonneg_left hc₁
  have hh : earlierGraph s j K C ≤ c₁/s.startTime*τ := by
    have hu := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 8*(K+C))
    unfold earlierGraph c₁
    field_simp
    apply div_le_div_of_nonneg_right _ he.le
    linarith only [hu]
  have hb (P : Op) (hP : ‖P‖ ≤ Q*Z) : earlierFormFee s j v P ≤ B₀ := by
    have hc : earlierFormFee s j v P =
        (‖kinetic v.2.1‖ * ((8*(10*q.setup.δ)+128)/τ + 8*q.setup.potential/s.startTime)) + ‖P‖ := by
      unfold earlierFormFee formPrice
      field_simp
      ring
    rw [hc]
    have hv : (8*(10*q.setup.δ)+128)/τ + 8*q.setup.potential/s.startTime ≤
        earlierJetCoeff q K C/s.startTime := by
      refine (add_le_add (div_le_div_of_nonneg_left (by positivity) he hs) le_rfl).trans ?_
      rw [←add_div]
      exact div_le_div_of_nonneg_right ((show 8*(10*q.setup.δ)+128+8*q.setup.potential = c₂
        by unfold c₂;ring).trans_le h₂) he.le
    have hw := (mul_le_mul hq hv (by positivity) hQ)
    have hP' : ‖P‖ ≤ (1+C)*(Q*Z) := hP.trans (le_mul_of_one_le_left hZ (le_add_of_nonneg_right hC))
    exact (add_le_add hw hP').trans_eq (by unfold B₀; ring)
  refine ⟨?_,hb V ((le_add_of_nonneg_right (norm_nonneg V')).trans hx),
    hb V' ((le_add_of_nonneg_left (norm_nonneg V)).trans hx)⟩
  have hh' := hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₁ he.le) ht.le)
  have hu := mul_le_mul hq hh' (by unfold earlierGraph; positivity) hQ
  have hv := mul_le_mul hx
    (show τ*C ≤ τ*(1+C) from mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ht.le)
    (by positivity) hZ
  exact (add_le_add hu hv).trans_eq (by unfold B₀; ring)

end Room
end Gauge
end Critical.Shield.Method.Vary