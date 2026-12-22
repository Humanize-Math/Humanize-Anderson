import Critical.AnnulusConstantSmall
import Critical.OriginPointMask
import Critical.OriginMassSlope
import Critical.OriginMaskBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularConstantFirstBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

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

namespace Shot

variable (p : s.Shot y) (h : s.Room w)
local instance annularConstantFirstSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularConstantFirstBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open Tangent.Cylindrical.Local
open Shot (constantDirection)
open scoped ScoreNoise






local notation "a₀" => h.contact p.bound p.arc
local notation "j₀" => s.grid.firstFace y


theorem response_ground (z : ℕ → Ω) :
    (a₀).response z = (waveAt (a₀) z 0 : UnitTorusL2) := by
  have hz : (a₀).a.ω 0 = 1 := by
    change matrixSymbol h.data.G 0 = 1
    simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  have hb : ((a₀).base:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (a₀).base_pos.ne'
  rw [Contact.response,green_plane,shortAt,hz]
  rw [Complex.ofReal_inv]
  exact inv_smul_smul₀ hb _

theorem uniform_weight (z : ℕ → Ω) (hg : 0 ≤ w.2.1.2.1) :
    h.weightAt (Room.uniformInput (-w.2.1.2.1)) z ≤ w.2.1.2.1 := by
  simp only [Room.weightAt,Room.uniformInput,Room.initialJet,Room.rawJet,zero_mul,zero_smul,
    map_zero,smul_zero,zero_add,sub_zero,multiplication_one,norm_zero]
  refine max_le hg (ContinuousLinearMap.opNorm_le_bound _ hg ?_)
  intro f
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg hg]

theorem feedback_le (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j₀ < s.grid.k)
    {σ : ℝ} (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (a₀).S = σ^2)
    (hg : 0 ≤ w.2.1.2.1) :
    |∫ z in h.safe (j₀), p.tested h (h.feedback (j₀)) z ∂ν₀| ≤
      (∫ z, h.totalBill σ (j₀) z ∂ν₀) * w.2.1.2.1 := by
  let v := Room.uniformInput (-w.2.1.2.1)
  have he := h.one_mask hw v hj p.arc hs hu hπ ht
  rw [← Real.norm_eq_abs,← integral_mul_const,← integral_indicator (h.safe_meas p.bound)]
  refine norm_integral_le_of_norm_le ((h.totalBill_int σ (j₀)).mul_const w.2.1.2.1) ?_
  filter_upwards [he] with z hz
  have ht := h.totalBill_nn σ (j₀) z
  by_cases hh : z ∈ h.safe (j₀)
  · rw [indicator_of_mem hh,Real.norm_eq_abs,tested,p.response_ground h z,
      ← inner_conj_symm,Complex.conj_re]
    exact (Complex.abs_re_le_norm _).trans ((hz (h.safe_good hh)).trans
      (mul_le_mul_of_nonneg_left (uniform_weight h z hg) ht))
  rw [indicator_of_not_mem hh,norm_zero]
  exact mul_nonneg ht hg

end Shot
end Gauge
end Critical.Shield.Method.Vary
