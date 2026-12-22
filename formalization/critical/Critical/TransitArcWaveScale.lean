import Critical.OriginMaskPhase
import Critical.TransitArcOutputBound
import Critical.FastScreenLine

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPlaneFactorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open Tangent LinearFlow LinearFlow.Meter TwoLoop.Physical Strip Alarm.OffBall
local notation "t₀" => radiusTime y
local notation "m₀" => refSum (radiusTime y) 0 (0:Grid 4)
variable {n : ℕ}


open TwoLoop.Return
variable {k : Grid 4} {t : ℝ}

theorem wave_size (hk : lowProbe k) : squareSum (periodicFrequency 1 k) ≤ 128 := by
  rcases hk with rfl | ⟨i,j,rfl|rfl⟩
  · simp [squareSum,periodicFrequency]
  · exact Difference.direction_bound i j
  have he (d : Grid 4) : squareSum (periodicFrequency 1 (-d)) =
      squareSum (periodicFrequency 1 d) := by
    simp only [squareSum,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,mul_neg,neg_mul,neg_sq]
  rw [he]
  exact Difference.direction_bound i j

theorem wave_interval (hk : lowProbe k) (ht : 0 < t) :
    t⁻¹ ≤ refSum t 0 k ∧ refSum t 0 k ≤ 129+t⁻¹ := by
  have hx : ‖(0:Coordinates.Kinetic)‖ ≤ 1/8 := by norm_num
  have he : refSymbol 0 k = massiveFrequency 1 k := by
    rw [refSymbol,show G (0,0,0) = 1 by ext i j; simp [G],Modes.matrixSymbol_one]
  have hs : refSymbol 0 k ≤ 129 := by
    rw [he]
    change 1 + squareSum (periodicFrequency 1 k) ≤ _
    linarith only [wave_size hk]
  have hh : (refSum t 0 k)⁻¹ ≤ t := (green_scalar ht hx k).trans_le
    (cutoffGreenSymbol_le_time (refSymbol_pos hx k))
  exact ⟨(inv_le_comm₀ ht (refSum_pos ht hx k)).mpr hh,
    add_le_add hs (correctionSymbol_le_inv_time ht (refSymbol_pos hx k))⟩

theorem wave_shift (hk : lowProbe k) (ht : 0 < t) :
    |refSum t 0 k - refSum t 0 0| ≤ 129 := by
  have h₁ := wave_interval hk ht
  have h₂ := wave_interval (k:=0) (.inl rfl) ht
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem wave_scale (hk : lowProbe k) (ht : 0 < t) (hu : t ≤ 1) :
    |refSum t 0 k| ≤ 130/t := by
  have hh := wave_interval hk ht
  rw [abs_of_pos ((inv_pos.mpr ht).trans_le hh.1),div_eq_mul_inv]
  linarith only [hh.2,one_le_inv₀ ht |>.mpr hu]

theorem fixedColumn_norm (hk : lowProbe k) (ht : (a₀).S ≤ 1) (z : ℕ → Ω) :
    ‖p.fixedColumn h k z‖ ≤ 130/(β/2) := by
  have hs := (a₀).positive
  have hb := q.beta
  have ht' : radiusTime y ≤ 1 := by rw [← p.scan_time h]; exact ht
  have he := wave_scale hk (Mass.pos y) ht'
  rw [← p.scan_time h] at he
  rw [fixedColumn,marked,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have hv := ((a₀).fixedG z).le_of_opNorm_le ((a₀).fixed_spec h.near q.short z).2
    (torusOperatorMode 1 k)
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one _,mul_one] at hv
  rw [← p.scan_time h]
  exact (mul_le_mul he hv (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)

end Gauge.Shot
end Critical.Shield.Method.Vary
