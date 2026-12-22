import PaperAlignment.EarlierNearBound
import PaperAlignment.EarlierNearRemote

/-! Proximity estimates for the actual unmarked annular motions on one event. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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

theorem earlier_motion_close (hj : j < endIndex)
    (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (hγ : 0 < γ) (hγ' : γ ≤ κ) (hN : 2 ≤ N)
    (ha : d.MotionGradient e E κ (w.2.1.2.1*N^(1:ℝ)))
    (ha' : d.MotionTwin e E γ K₀)
    (hb : d.MotionPaid hj X H) (u : PT)
    (h : Regime C N θ) (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (hm : 4 ≤ m₀)
    (hn : m₀/2*obsR + motionWindow M N θ * rad j ≤ R)
    (hp : m₀/2*obsR + m.padding φ (h₀).data.i s.grid (obs) ≤ R)
    (hμ : μ ≤ twins W (testing R u.1)) (hE : ∀ᵐ z ∂μ, z.1 ∈ E ∧ z.2 ∈ E) :
    Capped μ 128 (fun z => Reading.report (obsA).positive (d.pointMotion e j X z.1) u -
        Reading.report (obsA).positive (d.pointMotion e j X z.2) u)
      (2*(Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*d.motionHeight X H j (obsR) κ 2)) := by
  have hm' : 0 ≤ m₀ := by linarith only [hm]
  have hu' : motionGap γ K₀ A (m₀/2) ≤ κ*(m₀/2/2) := by
    rw [motion_gap_eq hγ]
    refine le_trans (min_le_left _ _) ?_
    linarith only [mul_le_mul_of_nonneg_right hγ' hm',mul_nonneg hk.le hm']
  refine d.earlier_motion_twin e hj hu hk hg (d.earlier_gradient_boost e hg.le ha) hb u
    h ht hl (by linarith only [hm] : 2 ≤ m₀/2) hn hu' hμ hE ?_
  filter_upwards [hE,ae_mono hμ (d.earlier_gradient_remote e hg.le hN hk hγ hγ' ha ha' u
    hm' hp)] with z hz h' t
  exact h' hz.1 hz.2 t

def motionReport (j : ℕ) (X : TangentV) (u : PT) (z : ℕ → Ω) :=
  Reading.report (obsA).positive (d.pointMotion e j X z) u

def MotionBounds (E : Set (ℕ → Ω)) (κ γ K₀ : ℝ) :=
  ∀ (X : TangentV) {H : ℝ}, ‖forward (r₀) w.2.1.2.1 X‖ ≤ H →
  ∀ j < endIndex, rad j ≤ obsR → ∀ u : PT,
    Capped ((ν₀).restrict E) 128 (d.motionReport e j X u)
      (Real.exp (-κ*(dist u.1 u.2/obsR))*d.motionHeight X H j (obsR) κ 1) ∧
    ∀ m₀ R : ℝ, 4 ≤ m₀ → 4*(φ.radius+m.d.φ.radius) ≤ m₀ → m₀*obsR ≤ R →
      m₀/2*obsR + motionWindow M N θ * rad j ≤ R →
      Capped ((twins W (testing R u.1)).restrict (E ×ˢ E)) 128
        (fun z => d.motionReport e j X u z.1 - d.motionReport e j X u z.2)
        (2*(Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*d.motionHeight X H j (obsR) κ 2))

theorem earlier_motion_bounds (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (hγ : 0 < γ) (hγ' : γ ≤ κ) (hN : 2 ≤ N)
    (hw : w ∈ Plate β J A) (he : (obs) < s.grid.k)
    (h : Regime C N θ) (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (hE : MeasurableSet E)
    (ha : d.MotionGradient e E κ (w.2.1.2.1*N^(1:ℝ)))
    (ha' : d.MotionTwin e E γ K₀)
    (hb : ∀ (X : TangentV) {H : ℝ}, ‖forward (r₀) w.2.1.2.1 X‖ ≤ H →
      ∀ {j : ℕ} (hj : j < endIndex), d.MotionPaid hj X H) :
    d.MotionBounds e E κ γ K₀ := by
  intro X H hX j hj hs u
  have hp : d.MotionPaid hj X H := fun {_} hr => hb X hX hj hr
  refine ⟨d.earlier_motion_off e hj hu hk hg hE ha hp u,?_⟩
  intro m₀ R hm hδ hr hn
  have ht' := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (obs) ≤ RealAxis.HeatSymbol.time (-y) at ht'
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht'
  have heq : Real.sqrt ((obsR)^2) = obsR := Real.sqrt_sq (Real.exp_pos _).le
  have h₀' := ((d.fit.site_le h (Nat.zero_le j) hj.le).trans hs).trans_eq heq.symm
  have h₁ := d.tiny_padding hw he le_rfl h₀' ht'
  rw [heq] at h₁
  refine d.earlier_motion_close e hj hu hk hg hγ hγ' hN ha ha' hp u h ht hl hm hn ?_
    Measure.restrict_le_self (ae_restrict_mem (hE.prod hE))
  linarith only [h₁,hr,mul_le_mul_of_nonneg_right hδ (Real.exp_pos y).le]

end Board
end Gauge
end Critical.Shield.Method.Vary