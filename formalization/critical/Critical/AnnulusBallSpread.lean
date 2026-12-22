import Critical.AnnulusBallSeed
import Critical.AnnulusBallAverage
import Critical.AnnulusBallTrialSize
import Critical.AnnulusConstantUse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallSpreadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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



open Shot.Backheat Room

variable {l : ℕ}

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spread_channel (hk : k ≤ endIndex) (hw : w ∈ Plate β J A) (hφ : 2*φ.radius ≤ A)
    (hm : m.d.φ.radius ≤ A) (hl : l ≤ s.grid.k) (i : Fin (l+1)) (u : Fin k)
    (hi : i.val ≤ level s N θ u) :
    ((h₀).channels l i).ε*((h₀).channels l i).φ.radius ≤
      A^2/2/(lattice N A θ k u:ℝ) := by
  have hh := u.isLt.trans_le hk
  have h₁ := d.fit.pos hh.le
  have h₂ : A ≤ A^2/2 := by nlinarith only [s.large]
  rw [div_eq_mul_inv _ (lattice N A θ k u:ℝ),lattice,inv_order hh]
  refine le_trans (b:=A*rad u) ?_ (mul_le_mul_of_nonneg_right h₂ h₁.le)
  rw [mul_comm A]
  rw [channels]
  split
  · have hphase : -A + Real.log N/100 ≤ Tangent.Radii.phase N A θ u := by
      rw [←d.fit.time_zero]
      unfold Tangent.Radii.phase
      rw [Nat.cast_zero,sub_zero]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (sub_le_self _ (Nat.cast_nonneg _)) d.fit.width.le) _
    have he : (h₀).data.i.ε ≤ 2*rad u := by
      rw [show (h₀).data.i.ε = Real.exp (-(-w.1)) from record_scale (h₀).pos w.2.1]
      have hq := Real.exp_le_exp.mpr (show -(-w.1) ≤ Tangent.Radii.phase N A θ u by
        linarith only [hphase,hw.1,Real.log_pos d.fit.positive])
      linarith only [hq,(d.fit.brackets hh.le).1]
    change (h₀).data.i.ε*φ.radius ≤ _
    exact (mul_le_mul_of_nonneg_right he φ.radius_nonneg).trans
      (by linarith only [mul_le_mul_of_nonneg_left hφ h₁.le])
  · have he := (s.grid.logPoint_mono hi).trans (s.scheduled d.fit d.small hh.le).arc.1
    rw [Mesh.logPoint,min_eq_left ((Nat.le_of_lt_succ i.isLt).trans hl)] at he
    have hu := (Real.log_le_log_iff (Real.sqrt_pos.mpr (s.grid.pos _)) h₁).mp he
    exact mul_le_mul hu hm m.d.φ.radius_nonneg h₁.le

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pricing (hw : w ∈ Plate β J A) (hk : k ≤ endIndex) (hb : ∀ i < k,
    ∀ hi : i ≤ endIndex, d.Calibrated hi) (i : Fin k) :
    |mass (annulus N θ)/(s.scheduled d.fit d.small (i.isLt.le.trans hk)).denominator (h₀)| ≤
      4*A := by
  have hl : (1:ℝ) ≤ annulus N θ := by exact_mod_cast (d.grids hk).annulus
  have hu : mass (annulus N θ) ≤ 1 := inv_le_one_of_one_le₀
    (one_le_pow₀ (by linarith only [hl] : 1 ≤ (2:ℝ)*annulus N θ))
  let p := s.scheduled d.fit d.small (i.isLt.le.trans hk)
  have he : w.2.1.2.1/4 ≤ |p.denominator (h₀)| := by
    obtain ⟨hh,hc,_⟩ := hb i i.isLt (i.isLt.le.trans hk)
    rw [show p.denominator (h₀) = p.calibration (h₀) from hh]
    exact hc.trans (neg_le_abs _)
  have hg := d.origin_lower hw
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hg) s.pos.le
  rw [abs_div,abs_of_nonneg (by unfold mass; positivity : 0 ≤ mass (annulus N θ))]
  exact (div_le_div₀ zero_le_one hu (by positivity) he).trans
    ((div_le_iff₀ (by positivity)).mpr (by linarith only [hg]))

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem template (hk : k ≤ endIndex) (hc : (k:ℝ) ≤ A) :
    Tangent.Radii.window N M+2*annulus N θ+1 ≤ A^2/2 ∧
    volumePrice k (annulus N θ) (A^2) ≤ A^17 := by
  have ha := s.large
  have ht := s.pos
  have hu : (2:ℝ)*annulus N θ ≤ A := by
    unfold annulus
    have hN := zero_lt_one.trans d.fit.positive
    have hs := Nat.floor_le (by positivity : 0 ≤ N^(θ/2)/2)
    have hq := (Real.rpow_le_rpow_of_exponent_le d.fit.positive.le
      (show θ/2 ≤ 1 by linarith only [d.fit.power_le])).trans_eq (Real.rpow_one N)
    linarith only [hs,hq,d.fit.low]
  constructor
  · nlinarith only [(d.grids hk).step,ha,hu]
  have h₁ : 2*A^2+1 ≤ A^3 := by
    nlinarith only [ha, mul_le_mul_of_nonneg_right ha (sq_nonneg A)]
  refine (mul_le_mul hc (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 4)
    (pow_le_pow_left₀ (by positivity) hu 4) (by positivity) (by positivity)) (by positivity)
    ht.le).trans_eq ?_
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary

