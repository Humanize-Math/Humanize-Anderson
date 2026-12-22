import PaperAlignment.EarlierBriefLocalAt
import PaperAlignment.EarlierSplitComplex

/-! Cut the two signed kernels to the same polynomially bounded family of physical cells and combine them. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniTrimUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel

variable {hσ : 0 < σ} {κ D D₀ r V : ℝ} {K₁ : PT → ℂ}
variable {d} {e}

theorem uni_trim {hi : i ≤ endIndex} {X : TangentV} (uσ : σ ≤ 1/100)
    (hr : 0 < r) (hk : 0 < κ) (hD : 0 ≤ D) (hh : D ≤ D₀*A^f)
    (hV : 0 ≤ V) (hK : Integrable K₁ ν₂)
    (hker : ∀ u, ‖K₁ u‖ ≤ V*stripEnvelope p r κ (D/r^8) u)
    (hpaid : briefLocalTail hk D₀ A σ f * ((d.site hi).S * ‖d.current hi hi X v‖) ≤ R) :
    let F (u : PT) := d.briefWarmEntry hσ hi X u v
    ‖(∫ u, K₁ u*F u ∂ν₂) - ∫ u, (stripBox p (A^3*r)).indicator K₁ u*F u ∂ν₂‖ ≤ V * R := by
  intro F
  let b := d.site hi
  let T := d.current hi hi X v
  have hb := d.fit.pos hi
  have hb' : rad i ≤ 1 := (Real.log_nonpos_iff hb.le).mp ((d.radius_upper hi).trans
    (by linarith only [s.pos]))
  have hS : b.S ≤ 1 := by
    change (d.site hi).S ≤ 1
    rw [d.site_time]
    exact pow_le_one₀ hb.le hb'
  have he (u : PT) : F u = Reading.shortReport b.positive hσ T u :=
    d.strip_row hi X v hσ u
  have hF : Continuous F := by
    rw [funext he]
    exact continuous_const.mul (continuous_physicalHeatSmoothedKernel (mul_pos hσ b.positive) T)
  have hf (u : PT) : ‖F u‖ ≤ shortProbeConstant σ * (b.S*‖T‖) := by
    rw [he];exact strip_short_report hσ b.positive hS (uσ.trans (by norm_num)) T u
  have hB := (norm_nonneg _).trans (hf p)
  have hw : StripKernel p r (κ/2) (V*D/r^8) K₁ := by
    refine ⟨hK,fun u => (hker u).trans_eq ?_⟩
    unfold stripEnvelope
    rw [show 2*(κ/2)=κ by ring]
    ring
  have ht := strip_tail (p:=p) (R:=A^3) (D:=V*D) hr (half_pos hk)
    (mul_nonneg hV hD) hB hF hf hK (fun u hu => hw.far (by positivity) hr (half_pos hk) u hu)
  rw [show κ/2/3=κ/6 by ring] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hV) (sq_nonneg _))
      (Real.exp_pos _).le) hB).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hpaid hV)
  unfold briefLocalTail b T
  ring

def uniCombine (A r : ℝ) (p : PT) (K₁ K₂ : PT → ℂ) : PT → ℂ :=
  (stripBox p (A^3*r)).indicator K₁ - (stripBox (p.2,p.2) (A^3*(A^3*r))).indicator K₂

theorem uni_combine_integrable {K₂ : PT → ℂ} (h₁ : Integrable K₁ ν₂) (h₂ : Integrable K₂ ν₂)
    (A r : ℝ) (p : PT) : Integrable (uniCombine A r p K₁ K₂) ν₂ :=
  (h₁.indicator (stripBox_meas p _)).sub (h₂.indicator (stripBox_meas (p.2,p.2) _))

theorem uni_combine_eq {K₂ : PT → ℂ} (h₁ : Integrable K₁ ν₂) (h₂ : Integrable K₂ ν₂)
    (A r : ℝ) (p : PT) {F : PT → ℂ} (hF : Continuous F) :
    (∫ u, uniCombine A r p K₁ K₂ u*F u ∂ν₂) =
      (∫ u, (stripBox p (A^3*r)).indicator K₁ u*F u ∂ν₂) -
      (∫ u, (stripBox (p.2,p.2) (A^3*(A^3*r))).indicator K₂ u*F u ∂ν₂) := by
  have hb : ∃ B, ∀ u, ‖F u‖ ≤ B := by
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    exact ⟨B,fun u => hB u (mem_univ _)⟩
  have hh {V : PT → ℂ} (hv : Integrable V ν₂) : Integrable (fun u => V u * F u) ν₂ := by
    simpa only [mul_comm] using hv.bdd_mul hF.aestronglyMeasurable hb
  simp only [uniCombine,Pi.sub_apply,sub_mul]
  exact integral_sub (hh (h₁.indicator (stripBox_meas p _)))
    (hh (h₂.indicator (stripBox_meas (p.2,p.2) _)))

theorem uni_combine_vanish {K₂ : PT → ℂ} (hA : 1 ≤ A) (hr : 0 < r)
    {u : PT} (h₁ : u ∉ stripBox p (A^3*(A^3*r))) (h₂ : u ∉ stripBox (p.2,p.2) (A^3*(A^3*r))) :
    uniCombine A r p K₁ K₂ u = 0 := by
  have hu : u ∉ stripBox p (A^3*r) := fun h => h₁ (le_trans h
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr.le (one_le_pow₀ hA))
      (pow_nonneg (zero_le_one.trans hA) 3)))
  rw [uniCombine,Pi.sub_apply,Set.indicator_of_not_mem hu,Set.indicator_of_not_mem h₂,sub_zero]


end Board
end Gauge
end Critical.Shield.Method.Vary
end