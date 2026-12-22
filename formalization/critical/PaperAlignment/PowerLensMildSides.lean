import PaperAlignment.PowerLensMildAnnular
import PaperAlignment.PowerLensMildSignals
import PaperAlignment.EarlierBriefTwinDef
import PaperAlignment.EarlierNearSumSides
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildRemoteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

variable {E : Set (ℕ → Ω)} {z : ℕ → Ω} {γ K₀ : ℝ}
open Alarm.OffBall Alarm.Selection

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_gradient_boost (hg : 0 ≤ w.2.1.2.1)
    (ha : d.MildMotionGradient e hσ E κ (w.2.1.2.1*N^(1:ℝ))) :
    d.MildMotionGradient e hσ E κ (w.2.1.2.1*N^(2:ℝ)) := by
  have hu : w.2.1.2.1*N^(1:ℝ) ≤ w.2.1.2.1*N^(2:ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le d.fit.positive.le
      (by norm_num)) hg
  filter_upwards [ha] with z hz h
  obtain ⟨hl,hr⟩ := hz h
  constructor
  · intro p t
    exact (hl p t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) (Real.exp_pos _).le)
  intro p x t ht
  exact (hr p x t ht).trans (mul_le_mul_of_nonneg_right hu (by positivity))

theorem mild_gradient_remote (hg : 0 ≤ w.2.1.2.1) (hN : 2 ≤ N)
    (hk : 0 < κ) (hγ : 0 < γ) (hγ' : γ ≤ κ)
    (ha : d.MildMotionGradient e hσ E κ (w.2.1.2.1*N^(1:ℝ)))
    (hb : d.MildMotionTwin hσ e E γ K₀) (u : PT)
    (hm : 0 ≤ m₀)
    (hn : m₀/2*obsR + m.padding φ (h₀).data.i s.grid (obs) ≤ R) :
    ∀ᵐ z ∂twins W (testing R u.1), z.1 ∈ E → z.2 ∈ E → ∀ t : dir,
      ‖Reading.shortJump (obsA) hσ z.1 ((h₀).jointRate (π₀) (obs) z.1 t) u -
        Reading.shortJump (obsA) hσ z.2 ((h₀).jointRate (π₀) (obs) z.2 t) u‖ ≤
        w.2.1.2.1*N^(2:ℝ) * ‖t‖ * Real.exp (-(motionGap γ K₀ A (m₀/2))) := by
  have hN' := zero_lt_one.trans d.fit.positive
  by_cases hx : dist u.1 u.2 ≤ m₀/2*obsR/8
  · filter_upwards [hb u _ _ (by positivity) hx hn] with z hz h₁ h₂ t
    exact (hz h₁ h₂ t).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le d.fit.positive.le
        (by norm_num : (1:ℝ) ≤ 2)) hg) (norm_nonneg _)) (Real.exp_pos _).le)
  let hU := (OffBall.rawInfo W (testing R u.1)).le
  filter_upwards [(Twin.first ν₀ hU).quasiMeasurePreserving.ae ha,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae ha] with z h₁ h₂ a b t
  refine (norm_sub_le _ _).trans ((add_le_add ((h₁ a).1 u t) ((h₂ b).1 u t)).trans ?_)
  rw [←add_mul,←add_mul,←mul_add]
  have hν : N^(1:ℝ)+N^(1:ℝ) ≤ N^(2:ℝ) := by
    rw [Real.rpow_one,Real.rpow_two]
    nlinarith only [hN]
  refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hν hg) (norm_nonneg _))
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  have ht : m₀/16 ≤ dist u.1 u.2/obsR := (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith only [hx])
  rw [motion_gap_eq hγ]
  have hu : γ/64*(m₀/2) ≤ 2*κ*(dist u.1 u.2/obsR) := by
    linarith only [mul_le_mul_of_nonneg_right hγ' hm,mul_le_mul_of_nonneg_left ht hk.le,
      mul_nonneg hk.le hm]
  rw [neg_mul]
  exact neg_le_neg ((min_le_left _ _).trans hu)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildCloseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_motion_close (hj : j < endIndex)
    (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (hγ : 0 < γ) (hγ' : γ ≤ κ) (hN : 2 ≤ N)
    (ha : d.MildMotionGradient e hσ E κ (w.2.1.2.1*N^(1:ℝ)))
    (ha' : d.MildMotionTwin hσ e E γ K₀)
    (hb : d.MotionPaid hj X H) (u : PT)
    (h : Regime C N θ) (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (hm : 4 ≤ m₀)
    (hn : m₀/2*obsR + motionWindow M N θ * rad j ≤ R)
    (hp : m₀/2*obsR + m.padding φ (h₀).data.i s.grid (obs) ≤ R)
    (hμ : μ ≤ twins W (testing R u.1)) (hE : ∀ᵐ z ∂μ, z.1 ∈ E ∧ z.2 ∈ E) :
    Capped μ 128 (fun z => Reading.shortReport (obsA).positive hσ (d.pointMotion e j X z.1) u -
        Reading.shortReport (obsA).positive hσ (d.pointMotion e j X z.2) u)
      (2*(Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*d.motionHeight X H j (obsR) κ 2)) := by
  have hm' : 0 ≤ m₀ := by linarith only [hm]
  have hu' : motionGap γ K₀ A (m₀/2) ≤ κ*(m₀/2/2) := by
    rw [motion_gap_eq hγ]
    refine le_trans (min_le_left _ _) ?_
    linarith only [mul_le_mul_of_nonneg_right hγ' hm',mul_nonneg hk.le hm']
  refine d.mild_motion_twin e hσ hj hu hk hg (d.mild_gradient_boost e hσ hg.le ha) hb u
    h ht hl (by linarith only [hm] : 2 ≤ m₀/2) hn hu' hμ hE ?_
  filter_upwards [hE,ae_mono hμ (d.mild_gradient_remote e hσ hg.le hN hk hγ hγ' ha ha' u
    hm' hp)] with z hz h' t
  exact h' hz.1 hz.2 t

def mildReport (j : ℕ) (X : TangentV) (u : PT) (z : ℕ → Ω) :=
  Reading.shortReport (obsA).positive hσ (d.pointMotion e j X z) u

end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildSidesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}


open FreeSum
set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_motion_pair (hj : j < endIndex)
    (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (hγ : 0 < γ) (hγ' : γ ≤ κ) (hN : 2 ≤ N)
    (ha : d.MildMotionGradient e hσ E κ (w.2.1.2.1*N^(1:ℝ)))
    (ha' : d.MildMotionTwin hσ e E γ K₀)
    (hb : d.MotionPaid hj X H) (u : PT)
    (h : Regime C N θ) (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (hm : 4 ≤ m₀)
    (hn : m₀/2*obsR + motionWindow M N θ * rad j ≤ R)
    (hp : m₀/2*obsR + m.padding φ (h₀).data.i s.grid (obs) ≤ R)
    :
    ∃ U : (ℕ → Ω) → ℝ,
      Bound ν₀ 128 U (Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*d.motionHeight X H j (obsR) κ 2) ∧
      ∀ᵐ z ∂twins W (testing R u.1), z.1 ∈ E → z.2 ∈ E →
        ‖d.mildReport e hσ j X u z.1 - d.mildReport e hσ j X u z.2‖ ≤ U z.1 + U z.2 := by
  have hm' : 0 ≤ m₀ := by linarith only [hm]
  have hu' : motionGap γ K₀ A (m₀/2) ≤ κ*(m₀/2/2) := by
    rw [motion_gap_eq hγ]
    refine le_trans (min_le_left _ _) ?_
    linarith only [mul_le_mul_of_nonneg_right hγ' hm',mul_nonneg hk.le hm']
  obtain ⟨b⟩ := Seed.cover (Real.exp_pos y)
  have hg' := mul_nonneg hg.le (Real.rpow_nonneg (by linarith only [hN] : 0 ≤ N) (2:ℝ))
  obtain ⟨U,hU,hU'⟩ := mild_motion_sides hσ (h:=h₀) (k:=obs) (a:=obsA) (by decide : 128 ≠ 0)
    hg' (Real.exp_pos _) hu hk hu' b (d.annularVelocity hj X) u (hb (Real.exp_pos _) b)
  rw [←d.motion_height_id hg]
  refine ⟨U,hU,?_⟩
  let hU₀ := (OffBall.rawInfo W (testing R u.1)).le
  have h₁ := (Twin.first ν₀ hU₀).quasiMeasurePreserving
  have h₂ := (Twin.second ν₀ hU₀).quasiMeasurePreserving
  have hi := d.mild_gradient_boost e hσ hg.le ha
  filter_upwards [h₁.ae (d.mild_motion_entry e hσ hj X),h₂.ae (d.mild_motion_entry e hσ hj X),
    h₁.ae hi,h₂.ae hi,d.mild_gradient_remote e hσ hg.le hN hk hγ hγ' ha ha' u hm' hp,
    d.earlier_velocity_inner b hj X h ht hl _ (by linarith only [hm] : 2 ≤ m₀/2) (Real.exp_pos _) hn]
      with z hq hr ha hb h' hi hs ht
  unfold mildReport
  rw [hq u,hr u]
  exact hU' z.1 z.2 (ha hs).2 (hb ht).2 (h' hs ht) hi

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildSumSidesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
open private earlier_interval_sides from PaperAlignment.EarlierNearSumSides
theorem mild_motion_sides_interval (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (hγ : 0 < γ) (hγ' : γ ≤ κ) (hN : 2 ≤ N)
    (hw : w ∈ Plate β J A) (he : (obs) < s.grid.k)
    (h : Regime C N θ) (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (ha : d.MildMotionGradient e hσ E κ (w.2.1.2.1*N^(1:ℝ)))
    (ha' : d.MildMotionTwin hσ e E γ K₀)
    (hb : ∀ {j : ℕ} (hj : j < endIndex), d.MotionPaid hj X H)
    (hs : (r₀) ≤ obsR) (hk' : k ≤ endIndex) (u : PT)
    (hm : 4 ≤ m₀) (hδ : 4*(φ.radius+m.d.φ.radius) ≤ m₀)
    (hr : m₀*obsR ≤ R)
    (hn : ∀ j ∈ Finset.Ico i k, m₀/2*obsR + motionWindow M N θ * rad j ≤ R) :
    ∃ U : (ℕ → Ω) → ℝ,
      Bound ν₀ 128 U (Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*
        (∑ j ∈ Finset.Ico i k, d.motionHeight X H j (obsR) κ 2)) ∧
      ∀ᵐ z ∂twins W (testing R u.1), z.1 ∈ E → z.2 ∈ E →
        ‖d.shortAnnularEntry hσ e i k X u z.1 - d.shortAnnularEntry hσ e i k X u z.2‖ ≤ U z.1 + U z.2 := by
  rw [Finset.mul_sum]
  refine earlier_interval_sides (Finset.Ico i k) (V:=fun j => d.mildReport e hσ j X u) ?_
  intro j hj
  have hj' := (Finset.mem_Ico.mp hj).2.trans_le hk'
  have ht' := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (obs) ≤ RealAxis.HeatSymbol.time (-y) at ht'
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht'
  have heq : Real.sqrt ((obsR)^2) = obsR := Real.sqrt_sq (Real.exp_pos _).le
  have h₀' := hs.trans_eq heq.symm
  have h₁ := d.tiny_padding hw he le_rfl h₀' ht'
  rw [heq] at h₁
  refine d.mild_motion_pair e hσ hj' hu hk hg hγ hγ' hN ha ha' (fun {_} h => hb hj' h) u h ht hl hm (hn j hj) ?_
  linarith only [h₁,hr,mul_le_mul_of_nonneg_right hδ (Real.exp_pos y).le]

end Board
end Gauge
end Critical.Shield.Method.Vary
end

