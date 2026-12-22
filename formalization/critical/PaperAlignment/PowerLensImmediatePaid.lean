import PaperAlignment.PowerLensImmediateZero
import PaperAlignment.PowerLensImmediateAll

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediatePaidulMildReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}


variable [HeatRatio]
open Shot Tangent.FreeSum Alarm.OffBall
variable {r D v g : ℕ} {a₁ H κ G N₁ Q : ℝ} {X : TangentV} {E S : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (r₀) X


variable {m₀ v₀ o : ℕ} {a : ℝ}

def RecentPaid (d : Board s w N θ M) (X : TangentV) (H : ℝ) (j : ℕ)
    (e : s.Shot y) (v o : ℕ) (E : Set (ℕ → Ω)) (κ : ℝ) :=
  ∀ (u : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
    (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.ScaleGate y (T l)) →
    let μ := (ν₀).restrict (E ∩ (⋃ l ∈ I, T l))
    ∀ {k}, j ≤ k → k ≤ j+1 →
    Bound μ 128 (d.RecentVelocity hσ e k X u)
      ((A^v)⁻¹*(Real.exp (-κ*(dist u.1 u.2/Real.exp y))*d.mildFullMajor hσ X H j))

theorem immediate_paid (uσ : σ ≤ 1/100)
    (hj : j < endIndex) (hreg : Regime C N θ) (hn : 2 ≤ N) (hlog : 100 ≤ Real.log N)
    (hr : recentDepth θ ≤ r) (hD : r+5 ≤ D)
    (hφ : 2*φ.radius ≤ A) (hμ : m.d.φ.radius ≤ A)
    (hy : rad j ≤ Real.exp y) (hy' : Real.exp y ≤ rad (j+1))
    (hu : Real.exp y ≤ 1) (ht : y ≤ -β*A) (ht' : A^(m₀+32)*(r₀) ≤ Real.exp y)
    (hp : 0 < κ) (hg : 0 ≤ G) (hp' : packing (κ/2) ≤ A) (hg' : G ≤ A)
    (hE : MeasurableSet E) (hw : d.MildMotionGradient e hσ E κ G)
    (hrate : ImmediateRate A (L+14) (overhead θ D + (r+13)) (v+o))
    (he : d.LensMovingRates (immediate_order (overhead θ D + (r+13)) (v+o)) (256*((L+14)+4)))
    (hX : TrialBudget s w (r₀) X (A^6*H)) (hp₀ : d.ShortPointOrders hσ X 128 a)
    (hz : forward (r₀) w.2.1.2.1 X = 0 →
      ∀ {i k}, i ≤ k → k ≤ endIndex → ∀ u, Capped ν₀ 256 (d.shortAnnularEntry hσ e i k X u) 0)
    (hregis : ∀ {H' : ℝ}, 0 ≤ H' →
      ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H' →
      forward (r₀) w.2.1.2.1 X ≠ 0 →
      ind j ∈ between s N θ j →
      (∀ i ≤ j, d.physicalReadings.D i X ≤ A^(j-i)*H') →
      A^m₀ * s.grid.t 0 < s.grid.t (ind j+1) →
      let a₁ := A^(r+13)*H'/(σ₀)
      d.Restarts j (ind j) (j-r) D 15 a₁ (Real.exp (L*A)) X ∧
      d.Register J j (ind j) (j-r) D 15 a₁ (Real.exp (L*A)) X ∧ Margin A θ D (v+o)) :
    d.RecentPaid hσ X H j e v o E κ := by
  intro u ι I T hI hT μ k hjk hk
  have hA := s.pos
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right hX.nn (pow_pos hA 6)
  have hQ := (d.contact_q_positive hσ hj.le X hh hlog).1
  by_cases hn' : forward (r₀) w.2.1.2.1 X = 0
  · have hh' := d.immediate_zero_cost e hσ hreg hn hj hjk hk hy X u
      (fun hi => hz hn' hi (hk.trans hj) u)
    exact (hh'.mono_measure Measure.restrict_le_self).mono
      (mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le hQ))
  obtain ⟨hl,hu'⟩ := d.immediate_start hreg hj hy' ht'
  have hv := d.immediate_velocity hσ hj.le hlog hh hX
  obtain ⟨h₁,h₂,h₃⟩ := hregis (mul_nonneg (pow_nonneg hA.le 6) hQ) hv hn'
    (d.level_inside hreg hj) (d.immediate_past hσ uσ hreg hj.le hp₀ hh) hu'
  refine d.immediate_all e hσ h₂ h₁ hk h₃ hQ ((balancing_norm hA.le hn').trans hv)
    (g:=r+13) ?_ hreg hn hr hD hjk hφ hμ hy hy' hu ht hl hp hg hp' hg' hE hw
    hrate he u I T hI hT
  have hσ' : (σ₀) ≠ 0 := (Shot.factor_pos A (r₀) w.2.1.2.1 X).ne'
  exact le_of_eq (by field_simp)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
