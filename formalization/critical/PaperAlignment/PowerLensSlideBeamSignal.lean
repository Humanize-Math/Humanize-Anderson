import PaperAlignment.PowerLensSlideCenter
import PaperAlignment.PowerRealPaper

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slideBeamSignalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance slideBeamSignalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slideBeamSignalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

set_option Elab.async false
open Shot Even
variable {dP : ℝ}

attribute [local fun_prop] continuous_physicalHeatVector

theorem beam_centered (hj : j < endIndex)
    (hL : 0 ≤ L) (ha : ∀ p : PT, eLpNorm (d.sourceEntry hj X p) (RealOrder.order dP) ν₀ ≤ ENNReal.ofReal L) (x : PT) :
    let a := d.site hj.le
    let T := d.current hj.le hj.le X
    MomentBound ν₀ dP (fun z => Reading.report a.positive (T z - ∫ b, T b ∂ν₀) x) (2*L) := by
  intro a T
  let r := s.scheduled d.fit d.small hj.le
  let f (U : Op) := Reading.report a.positive U x
  have hc : Continuous f := by unfold f Reading.report physicalHeatSmoothedKernel; fun_prop
  have he : MomentBound ν₀ dP (fun z => f (T z)) L :=
    ⟨hL,hc.comp_aestronglyMeasurable (d.current_global_meas hj.le hj.le X),ha x⟩
  have hn : ‖f (∫ b, T b ∂ν₀)‖ ≤ L := by
    by_cases hi : Integrable T ν₀
    · change ‖r.cubeEntry (h₀) (∫ b, T b ∂ν₀) x‖ ≤ _
      rw [r.cubeEntry_mean (h₀) _ hi]
      exact he.mean
    rw [integral_undef hi]
    simp only [f,Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.zero_apply,
      inner_zero_right,mul_zero,norm_zero]
    exact hL
  have hz := Even.MomentBound.constant (μ:=ν₀) (p:=dP) hn
  rw [two_mul]
  convert he.sub hz using 1
  funext z
  change f (T z - _) = f (T z) - f _
  simp only [f,Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right,mul_sub]

theorem beam_cube (hj : j < endIndex)
    (hL : 0 ≤ L) (ha : ∀ p : PT, eLpNorm (d.sourceEntry hj X p) (RealOrder.order dP) ν₀ ≤ ENNReal.ofReal L) (u : UnitTorus) :
    let T := d.current hj.le hj.le X
    let p := s.scheduled d.fit d.small hj.le
    MomentBound ν₀ dP (fun z => p.cubeIntegral (h₀) (rad j) (M*Real.log N) (T z - ∫ b, T b ∂ν₀) u)
      ((2*(|M*Real.log N|+1))^4*(2*L)) := by
  intro T p
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  let c := Shot.cube (rad j) (M*Real.log N) u
  let ℓ := M*Real.log N
  let V := ∫ b, T b ∂ν₀
  let f (z : Op × (PT)) := (p.cubeEntry (h₀) (z.1 - V) z.2).re
  let F (z : (ℕ → Ω) × (PT)) := f (T z.1,z.2)
  have hf : Continuous f := by
    unfold f Shot.cubeEntry physicalHeatSmoothedKernel
    fun_prop
  have hm (ν : Measure (PT)) (hν : IsProbabilityMeasure ν) :
      AEStronglyMeasurable F ((ν₀).prod ν) := by
    have hh := (d.current_global_meas hj.le hj.le X).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν:=ν))
    have he := (hf.comp_aestronglyMeasurable
      (hh.prodMk measurable_snd.aestronglyMeasurable))
    exact he
  have hb (p : PT) := d.beam_centered hj hL ha p
  have hz := Even.MomentBound.set_average (ρ:=volume) (hb (u,u)).pos hm
    (fun p => (hb p).major (hb p).measured.re
      (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (Complex.abs_re_le_norm _))) c
  have hp := d.fit.pos hj.le
  have hv := hz.scale ((rad j ^ 8)⁻¹)
  have he : ‖(rad j ^ 8)⁻¹‖ * (volume.real c * (2*L)) ≤
      (2*(|M*Real.log N|+1))^4*(2*L) := by
    rw [Real.norm_of_nonneg (by positivity),←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hb (u,u)).pos
    rw [inv_mul_le_iff₀ (by positivity)]
    exact Shot.cube_volume hp ℓ u
  simpa only [F,f,V,c,Shot.cubeIntegral,smul_eq_mul] using hv.mono he

theorem beam_walk (hj : j < endIndex)
    (hL : 0 ≤ L) (ha : ∀ p : PT, eLpNorm (d.sourceEntry hj X p) (RealOrder.order dP) ν₀ ≤ ENNReal.ofReal L) (u : UnitTorus) :
    MomentBound ν₀ dP ((d.walk X (j+1) j).read u)
      (cellPrice N M * (2*L) / Shot.factor A (r₀) w.2.1.2.1 X) := by
  have hb := d.beam_cube hj hL ha u
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hme : Measurable ((d.walk X (j+1) j).read u) :=
    (d.walk X (j+1) j).measured.comp (measurable_const.prodMk measurable_id)
  refine (hb.weighted (by positivity : 0 ≤ c⁻¹) hme.aestronglyMeasurable ?_).mono (le_of_eq (inv_mul_eq_div _ _))
  filter_upwards [d.row_formula hj X (Nat.lt_succ_self j)] with z hz
  rw [hz u,Real.norm_eq_abs]
  by_cases h : z ∈ d.good
  · rw [indicator_of_mem h]
    refine (Shot.trim_self _ _).trans ?_
    rw [abs_div,abs_of_pos (Shot.factor_pos _ _ _ _),inv_mul_eq_div,Real.norm_eq_abs]
    exact le_rfl
  rw [indicator_of_not_mem h,abs_zero]
  positivity

end Board
end Gauge
end Critical.Shield.Method.Vary
end
