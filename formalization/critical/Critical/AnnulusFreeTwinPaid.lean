import Critical.AnnulusFreeTwinDirection
import Critical.AnnulusFreeTwinTrack
import Critical.AnnulusFreeMaterialLp



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularTwinSectorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000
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

local instance annularTwinSectorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularTwinSectorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))


variable {d} {κ Y : ℝ}

theorem TraceFees.paid [NeZero (ord)] (hj : j < endIndex)
    {G : C₁ → (ℕ → Ω) → (D₀) →L[ℝ] ℝ}
    {t : UnitTorus} (h : TraceFees (s:=s) (j:=j) (N:=N) (θ:=θ) (M:=M) t g κ G)
    (hq : Shortage N θ M)
    (hu : θ ≤ 1) (hl : 100 ≤ Real.log N) (hg : 0 < g) (ht : g ≤ 1)
    (hc : Clearance N θ (c₁) (ord) (L₁))
    (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ allowance N θ)
    (hd₀ : g/4 ≤ |d.rowDen hj|) (hi : d.Genuine hj X H t)
    {H₁ : Set (ℕ → Ω)} (hM₁ : MeasurableSet H₁) (hH : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hh : 0 ≤ H) (hD : (load₀).D j X ≤ H)
    (hga : 1 ≤ g*A) (hn : 64 ≤ N) (hs : 0 < θ)
    (hσ : normal256 ≤ N) (hτ : Turn.stop ≤ N) {ε : ℝ}
    (hε : 153*H/N^5 ≤ ε) (S : Set (ℕ → Ω)) (i : C₁) :
    FreeSum.Bill ((ν₀).restrict S) (fun z =>
      G i z (d.stepDirection hj X z t) -
        Response.focused ν₀ (OffBall.regions W) H₁ t (σ₁) ((K₀)/8*g) G i z (d.stepDirection hj X z t)) (ε/8) := by
  have hN := zero_lt_one.trans_le hq.large
  have hres : 0 ≤ reserve N H := by unfold reserve; positivity
  have hD₁ := (d.reading_nonnegative X j hj.le).1
  have hR : 0 ≤ (load₀).D j X + reserve N H/2 := by positivity
  have hres' : reserve N H ≤ H := by
    have hu' : N^(1/5000:ℝ)*N^(-1/8:ℝ) ≤ 1 := by
      rw [←Real.rpow_add hN]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn]) (by norm_num)
    unfold reserve
    linarith only [mul_le_mul_of_nonneg_right hu' hh,hh]
  have hR' : (load₀).D j X + reserve N H/2 ≤ 2*H := by
    linarith only [hres',hD,hh]
  have hy := d.step_256 hj t hn hl hh hv hg hga hd₀ hσ hτ
  have hh' : 0 ≤ ε := (show 0 ≤ 153*H/N^5 by positivity).trans hε
  have hsig := h.twin hj (G:=G) hq hu hl hg ht hc hk hd₀ hR hi hH hy i
  have hm := d.step_measured hj X t
  have hi' : StronglyMeasurable (Response.focused ν₀ (OffBall.regions W) H₁ t (σ₁) ((K₀)/8*g) G i) :=
    aperture_local hM₁ (OffBall.rawInfo W _).le
  refine ⟨by positivity, (beam_link (h.measured i) hm).sub (beam_link hi' hm), ?_⟩
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (hsig.trans (ENNReal.ofReal_le_ofReal (twin_loss hn d.fit.low hs hg hR hR' hh hε)))

end Board
end Gauge
end Critical.Shield.Method.Vary
