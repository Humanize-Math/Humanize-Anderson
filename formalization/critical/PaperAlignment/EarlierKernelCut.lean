import PaperAlignment.EarlierKernelUnsafe
import PaperAlignment.AmplitudeBoard
import Critical.MeterPlane
import Critical.AnnulusBallSeed
import Critical.TangentDuoCrudeStart
import PaperAlignment.PowerLensCrudeExact
import PaperAlignment.PowerLensSlideReadCurrent

/-! The ignored part of the mean has one common signed correction for every Fourier mode, including both scalar readings. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierKernelCutUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return.Difference TwoLoop.Physical
open Tangent.Anchored
open scoped ENNReal
local notation "load₀" => d.physicalReadings
local notation "Grid₄" => Grid 4
local notation "endLev" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "k₀" => level s N θ
variable {X : TangentV} {H σ : ℝ}


local notation "idx₀" => Nat.zero_le (endIndex)

def kernelLost (hj : j ≤ endIndex) (X : TangentV) (k : Grid₄) : ℝ :=
  (shortAt (d.site hj) k)⁻¹ ^ 2 * obs k (d.kernelOutside hj X)

theorem kernel_lost_mode (hj : j ≤ endIndex) (X : TangentV) (k : Grid₄) :
    let a := d.site hj
    d.kernelLost hj X k =
      (Anchored.realTest (inverseWave a k) (d.kernelOutside hj X)).re := by
  intro a
  change _ = Anchored.wave a (fun _ => d.kernelOutside hj X) k (fun _ => Classical.arbitrary Ω)
  exact (wave_eq a (fun _ => d.kernelOutside hj X) k _).symm

theorem kernel_total_mode (hσ : 0 < σ) (hh : d.ShortPointOrders hσ X 128 H)
    (hj : j ≤ endIndex) :
    fourierMean (d.site hj) ν₀ (d.invVariation hj (idx₀) X) =
      fun k => d.meanField j X k + d.kernelLost hj X k := by
  let p := s.scheduled d.fit d.small hj
  let a := d.site hj
  let V := d.invVariation hj (idx₀) X
  have ha : Integrable V ν₀ := (d.invVariation_mem hσ hh hj (idx₀)).integrable (by norm_num)
  funext k
  let L := Anchored.realTest (inverseWave a k)
  rw [d.kernel_restricted_mode hj X k,←d.kernel_unmoved hj X]
  have hc : (d.kernelLost hj X k : ℂ) = L (d.kernelOutside hj X) := by
    rw [d.kernel_lost_mode]
    rfl
  apply Complex.ofReal_injective
  rw [fourierMean,Complex.ofReal_add,hc,← integral_complex_ofReal,← integral_complex_ofReal]
  change (∫ z, L (V z) ∂ν₀) = (∫ z in (h₀).safe (k₀ j), L (V z) ∂ν₀) + L (d.kernelOutside hj X)
  exact (integral_add_compl ((h₀).safe_meas p.bound) (L.integrable_comp ha)).symm.trans
    (congrArg (_ + ·) (L.integral_comp_comm ha.integrableOn))

theorem kernel_scalar_exact (hσ : 0 < σ) (hh : d.ShortPointOrders hσ X 128 H)
    (hj : j ≤ endIndex) :
    d.anchorMass hj (idx₀) X = (load₀).m j X + (rad j)^2*d.kernelLost hj X 0 ∧
    d.anchorKinetic hj (idx₀) X = Amplitude.axisRead ((load₀).z j X) + Anchored.slope (d.kernelLost hj X) := by
  rw [anchorMass,Anchored.mass,anchorKinetic,Anchored.kinetic,d.kernel_total_mode hσ hh hj,
    d.reading_mass j hj,d.axis_scalar_reading X j hj]
  dsimp only [Anchored.slope,Anchored.first,unit]
  constructor <;> ring


end Board
end Gauge
end Critical.Shield.Method.Vary
end

/-! Exceptional terms in the zero mode and kinetic projection have the same quantitative bound on all scheduled blocks. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierKernelLowUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return.Difference TwoLoop.Physical
open Tangent.Anchored
open scoped ENNReal
local notation "load₀" => d.physicalReadings
local notation "Grid₄" => Grid 4
local notation "endLev" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "k₀" => level s N θ
variable {X : TangentV} {H σ : ℝ}


local notation "idx₀" => Nat.zero_le (endIndex)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem kernel_small_time (hA : 2000 ≤ A) (hj : j ≤ endIndex) :
    (d.site hj).S ≤ 1/100 := by
  have hr := (Real.log_le_iff_le_exp (d.fit.pos hj)).mp (d.radius_upper hj)
  have he : Real.exp (-A/100) ≤ 1/10 := by
    rw [neg_div,Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith only [hA,Real.add_one_le_exp (A/100)])
  rw [d.site_time hj]
  exact (pow_le_pow_left₀ (d.fit.pos hj).le (hr.trans he) 2).trans (by norm_num)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem kernel_short_lower (hA : 2000 ≤ A) (hj : j ≤ endIndex) {k : Grid₄}
    (hk : frequency k ≤ 64) :
    (shortAt (d.site hj) k)⁻¹ ≤ 2/(d.site hj).S := by
  let a := d.site hj
  have hu : a.a.ω k ≤ 100 := by
    have hh := (h₀).cube.upper k
    rw [show massiveFrequency 1 k = 1+frequency k from rfl] at hh
    change matrixSymbol (h₀).data.G k ≤ 100
    linarith only [hh,hk]
  have hw : a.S * a.a.ω k ≤ 1 :=
    (mul_le_mul (d.kernel_small_time hA hj) hu (a.a.pos k).le (by norm_num)).trans (by norm_num)
  rw [←one_div,div_le_div_iff₀ (short_pos _ _) a.positive,one_mul]
  exact a.plane_lower k hw

theorem kernel_lost_bound (hA : 2000 ≤ A) (hj : j ≤ endIndex) (X : TangentV)
    {k : Grid₄} (hk : frequency k ≤ 64) :
    |d.kernelLost hj X k| ≤ (2/(d.site hj).S)^2 * ‖d.kernelOutside hj X‖ := by
  let F := d.kernelOutside hj X
  let v := torusOperatorMode 1 k
  have hv : ‖v‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  have he : |obs k F| ≤ ‖F‖ := by
    change |(⟪v,F v⟫_ℂ).re| ≤ _
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hv,one_mul]
    exact (F.le_opNorm _).trans_eq (by rw [hv,mul_one])
  rw [kernelLost,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (short_pos _ _).le)
    (d.kernel_short_lower hA hj hk) _) he (abs_nonneg _) (sq_nonneg _)

theorem kernel_lost_slope (hA : 2000 ≤ A) (hj : j ≤ endIndex) (X : TangentV) :
    |Anchored.slope (d.kernelLost hj X)| ≤ 2 * ((2/(d.site hj).S)^2 * ‖d.kernelOutside hj X‖) := by
  have hl := d.kernel_lost_bound hA hj X (k:=0) (by rw [origin_square]; norm_num)
  have hu := d.kernel_lost_bound hA hj X (k:=Anchored.first) (by rw [first_square]; exact unit_range.2)
  rw [Anchored.slope,abs_div]
  refine (div_le_self (abs_nonneg _) (unit_range.1.trans (le_abs_self _))).trans ?_
  exact (abs_sub _ _).trans ((add_le_add hl hu).trans_eq (two_mul _).symm)

theorem kernel_scalar_error (hσ : 0 < σ) (hh : d.ShortPointOrders hσ X 128 H)
    (hA : 2000 ≤ A) (hj : j ≤ endIndex) :
    let T := d.physicalReadings
    |d.anchorMass hj (idx₀) X - T.m j X| +
      |d.anchorKinetic hj (idx₀) X - Amplitude.axisRead (T.z j X)| ≤
        12 / (d.site hj).S * (Real.sqrt ((ν₀).real ((h₀).safe (k₀ j))ᶜ) * H) := by
  intro T
  have hl := d.kernel_lost_bound hA hj X (k:=0) (by rw [origin_square]; norm_num)
  have hu := d.kernel_lost_slope hA hj X
  have he := d.kernel_scalar_exact hσ hh hj
  have hs := (d.site hj).positive
  have h₁ := (d.kernel_small_time hA hj).trans (by norm_num : (1:ℝ)/100 ≤ 1)
  unfold T
  rw [he.1,he.2,add_sub_cancel_left,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _),←d.site_time hj]
  refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) h₁).trans hl) hu).trans ?_
  rw [←one_add_mul,←mul_assoc]
  refine (mul_le_mul_of_nonneg_left (d.kernel_outside_norm hσ hh hj) (by positivity)).trans_eq ?_
  field_simp
  <;> ring


end Board
end Gauge
end Critical.Shield.Method.Vary
end

/-! The exceptional event pays for the two inverse scales in the scalar projection. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierKernelBillUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return.Difference TwoLoop.Physical
open Tangent.Anchored
open scoped ENNReal
local notation "load₀" => d.physicalReadings
local notation "Grid₄" => Grid 4
local notation "endLev" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "k₀" => level s N θ
variable {X : TangentV} {H σ : ℝ}


local notation "idx₀" => Nat.zero_le (endIndex)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem kernel_unscale (h : Room.crudeReserve q B ≤ Real.exp A)
    (hj : j ≤ endIndex) :
    1/(d.site hj).S ≤ Real.exp (3*A) := by
  let p := s.scheduled d.fit d.small hj
  have he : s.startTime ≤ (d.site hj).S :=
    (s.grid.first _ p.bound).trans ((h₀).shot_before (d.level_open hj) p.arc)
  have hv : 1/s.startTime ≤ s.reserve :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left q.setup.bound) s.startTime_pos.le
  refine ((one_div_le_one_div_of_le s.startTime_pos he).trans
    (hv.trans (Room.crude_reserve s))).trans ?_
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]
  congr 1
  ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem kernel_unit_cost (hA : 2000 ≤ A) (h : Room.crudeReserve q B ≤ Real.exp A)
    (hj : j ≤ endIndex)
    (hs : (ν₀).real ((h₀).safe (k₀ j))ᶜ ≤ Real.exp (-256*((historyExponent m+2+60)*A))) :
    12 / (d.site hj).S * (Real.sqrt ((ν₀).real ((h₀).safe (k₀ j))ᶜ) *
      Real.exp ((historyExponent m+62)*A)) ≤ Real.exp (-1000*A) := by
  let x := (historyExponent m+62)*A
  have h₁ : 12 / (d.site hj).S ≤ Real.exp (4*A) := by
    have hu : 12 ≤ Real.exp A := by linarith only [hA,Real.add_one_le_exp A]
    rw [←mul_one_div]
    refine (mul_le_mul hu (d.kernel_unscale h hj) (by have := (d.site hj).positive; positivity)
      (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    congr 1
    ring
  have h₂ : Real.sqrt ((ν₀).real ((h₀).safe (k₀ j))ᶜ) ≤ Real.exp (-128*x) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hs.trans_eq ?_⟩
    rw [sq,←Real.exp_add]
    unfold x
    congr 1
    ring
  refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  unfold x
  linarith only [hA,mul_nonneg (historyExponent_nonneg m) s.pos.le]

theorem kernel_exp_error (hσ : 0 < σ)
    (hh : d.ShortPointOrders hσ X 128 (Real.exp ((historyExponent m+62)*A)*H))
    (hH : 0 ≤ H) (hA : 2000 ≤ A) (h : Room.crudeReserve q B ≤ Real.exp A)
    (hj : j ≤ endIndex)
    (hs : (ν₀).real ((h₀).safe (k₀ j))ᶜ ≤ Real.exp (-256*((historyExponent m+2+60)*A))) :
    let T := d.physicalReadings
    |d.anchorMass hj (idx₀) X - T.m j X| +
      |d.anchorKinetic hj (idx₀) X - Amplitude.axisRead (T.z j X)| ≤
        Real.exp (-1000*A)*H := by
  intro T
  refine (d.kernel_scalar_error hσ hh hA hj).trans ?_
  rw [←mul_assoc (Real.sqrt _),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (d.kernel_unit_cost hA h hj hs) hH


end Board
end Gauge
end Critical.Shield.Method.Vary
end

/-! The incoming mass and covariance are linear rows under the full, unconditioned law. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierKernelRowsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return.Difference TwoLoop.Physical
open Tangent.Anchored
open scoped ENNReal
local notation "load₀" => d.physicalReadings
local notation "Grid₄" => Grid 4
local notation "endLev" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "k₀" => level s N θ
variable {X : TangentV} {H σ : ℝ}


local notation "idx₀" => Nat.zero_le (endIndex)

def KernelFinite : Prop :=
  ∀ X : TangentV, Integrable (fun z =>
    (s.scheduled d.fit d.small (idx₀)).forwardMap (h₀) (r₀) z X) ν₀

theorem kernel_current_zero (X : TangentV) :
    d.current (idx₀) (idx₀) X = fun z =>
      (s.scheduled d.fit d.small (idx₀)).forwardMap (h₀) (r₀) z X := by
  funext z
  rw [d.current_eq (idx₀) (idx₀) X z,force,d.U_first X,Pi.zero_apply,sub_zero]
  rfl

theorem kernel_finite (hσ : 0 < σ) (hg : 0 < w.2.1.2.1)
    (hh : ∀ x : TangentV, ∃ E, d.ShortPointOrders hσ
      (Tangent.Match.trial 0 0 w.2.1.2.1 x) 128 E) : d.KernelFinite := by
  intro X
  let x : TangentV := (X.1,X.2.1,X.2.2.1/w.2.1.2.1,X.2.2.2)
  have he : Tangent.Match.trial 0 0 w.2.1.2.1 x = X := by
    simp [Tangent.Match.trial,x,mul_div_cancel₀ _ hg.ne']
  obtain ⟨E,h⟩ := hh x
  rw [he] at h
  have hm := d.current_integrable_beam hσ (idx₀) (idx₀) h
  rw [d.kernel_current_zero] at hm
  exact hm

def kernelMassRow (hf : d.KernelFinite) : Tangent.Match.Row MatrixData :=
  (r₀)^2 • Tangent.Match.average
    (T := (s.scheduled d.fit d.small (idx₀)).forwardMap (h₀) (r₀)) (μ := ν₀) hf 0

def kernelVarianceRow (hf : d.KernelFinite) : Tangent.Match.Row MatrixData :=
  let p := s.scheduled d.fit d.small (idx₀)
  Tangent.Match.variance (T := p.forwardMap (h₀) (r₀)) (μ := ν₀)
    (d.site (idx₀)) ν₀ (div_nonneg q.setup.bound s.startTime_pos.le)
    (fun z => (h₀).bounded p.bound (restore W z)) hf

theorem kernel_mass_row_eq (hf : d.KernelFinite) (X : TangentV) :
    d.anchorMass (idx₀) (idx₀) X = d.kernelMassRow hf X := by
  unfold anchorMass Anchored.mass fourierMean
  simp only [d.anchor_zero_wave,d.kernel_current_zero]
  rfl

theorem kernel_variance_row_eq (hf : d.KernelFinite) (X : TangentV) :
    d.anchorCov (idx₀) (idx₀) X = d.kernelVarianceRow hf X := by
  rw [d.anchor_covariance,sourceCovariance]
  simp only [d.kernel_current_zero]
  unfold kernelVarianceRow
  dsimp only
  rw [Tangent.Match.centered]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun z => mul_comm _ _


end Board
end Gauge
end Critical.Shield.Method.Vary
end
