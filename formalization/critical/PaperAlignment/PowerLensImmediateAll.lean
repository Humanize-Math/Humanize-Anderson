import PaperAlignment.PowerLensImmediateSensor
import PaperAlignment.PowerLensImmediateRate
import PaperAlignment.PowerLensImmediateUnion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediateAllulMildReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {o : ℕ}

theorem immediate_all
    (h : d.Register J j (ind j) (j-r) D 15 a₁ (Real.exp (L*A)) X)
    (hrest : d.Restarts j (ind j) (j-r) D 15 a₁ (Real.exp (L*A)) X)
    (hk : k ≤ j+1) (hm : Margin A θ D (v+o)) (hh : 0 ≤ H)
    (hσ₀ : (σ₀) ≤ Real.exp (13*A)*(A^6*H))
    (ha : (σ₀)*a₁ ≤ A^g * (A^6*H))
    (hreg : Regime C N θ) (hn : 2 ≤ N) (hr : recentDepth θ ≤ r)
    (hD : r+5 ≤ D) (hjk : j ≤ k) (hφ : 2*φ.radius ≤ A) (hμ : m.d.φ.radius ≤ A)
    (hy : rad j ≤ Real.exp y) (hy' : Real.exp y ≤ rad (j+1))
    (hu : Real.exp y ≤ 1) (ht : y ≤ -β*A) (ht' : A^28*s.startTime ≤ Real.exp y^2)
    (hp : 0 < κ) (hg : 0 ≤ G) (hp' : packing (κ/2) ≤ A) (hg' : G ≤ A)
    (hE : MeasurableSet E) (hw : d.MildMotionGradient e hσ E κ G)
    (hrate : ImmediateRate A (L+14) (overhead θ D + g) (v+o))
    (he : d.LensMovingRates (immediate_order (overhead θ D + g) (v+o)) (256*((L+14)+4)))
    (p : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)) (hI : (I.card:ℝ) ≤ A^o)
    (hT : ∀ i ∈ I, d.ScaleGate y (T i)) :
    Bound ((ν₀).restrict (E ∩ (⋃ i ∈ I, T i))) 128 (d.RecentVelocity hσ e k X p)
      ((A^v)⁻¹*(Real.exp (-κ*(dist p.1 p.2/Real.exp y))*H)) := by
  have hA := s.pos
  have hj : j < endIndex := h.last
  refine immediate_union I T hA (by positivity) hI
    (d.immediate_measured e hσ hreg hn hj hjk hk hy X p) ?_
  intro i hi
  obtain ⟨hs,hi'⟩ := he y ht ht' (hT _ hi)
  have hc := d.immediate_response e hσ h hrest hk hm (mul_nonneg (pow_nonneg hA.le 6) hh)
    hσ₀ ha hreg hn hr hD hjk hφ hμ hy hy' hu hp hg hE hw hs
    (fun u => hi' u _ (d.immediate_sensors hj hy)) p
  refine ⟨hs,hc.mono ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hrate hh) (packing_nonneg _)) (by positivity)).trans ?_
  exact (contact_thermal_power hA hp' hg hg' hh (v+o) _).trans_eq (by ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
