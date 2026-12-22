import Critical.ClockDiagonalLocal
import Critical.MeterBoundaryValues

/-! Sitewise regularity, with the integer-boundary comparison used only for positivity. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 85000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))




theorem scan_inner_cube (hn : 16384 ≤ N) (hk : 128*K ≤ N)
    (hx : Trajectory.Body.Safe β J M x) (hm : N ≤ M)
    (hs : ∀ i l, |TwoLoop.Physical.diff (v.observedMean x j t) i l| ≤ (K/N)/2) :
    matrixCube (v.observedMatrix x j t) (1/64) := by
  have hc : matrixCube (Trajectory.Body.G x) (1/128) :=
    Trajectory.Body.cube x (hx.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hn,hm]))))
  have hk' : K/N ≤ 1/128 := (div_le_iff₀ (by linarith only [hn])).mpr
    (by linarith only [hk])
  intro i l
  exact (abs_sub_le _ (Trajectory.Body.G x i l) _).trans
    ((add_le_add ((matrix_response hs i l).trans hk') (hc i l)).trans (by norm_num))

structure DiagonalSite (g : Gauge W φ m B A) (N : ℝ) (w : Input) : Prop where
  room : ∀ᶠ u in 𝓝 w, g.Room u
  shot : g.Shot (-N/100)
  modes : g.LocalModes N w
  pos : 0 < g.scanVar (-w.1) w.2.1 (-N/100)
  lower : 1/(8*N) ≤ g.scanVar (-w.1) w.2.1 (-N/100)
  interior : -w.1 < (⌊A⌋₊:ℝ)+1 →
    matrixCube (g.scanMatrix (-w.1) w.2.1 (-N/100)) (1/64) ∧ g.Differentiated N w


end Gauge
end Critical.Shield.Method.Vary
