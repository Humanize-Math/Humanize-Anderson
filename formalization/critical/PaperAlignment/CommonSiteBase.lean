import Critical.AlarmAlignBody
import Critical.ClockFrozenActual
import PaperAlignment.CommonSiteContact
import PaperAlignment.CommonSiteReference

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSiteBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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
open Reset LinearFlow LinearFlow.Meter
variable {c₀ : Contact (Space Ω) β}

theorem site_small : ∀ᶠ N : ℝ in atTop, Shield.Spatial.Small (Real.exp (-N/100)) := by
  filter_upwards [Shield.Spatial.face_large (by norm_num : (0:ℝ) < 1/50)] with N h
  apply h.shrink (Real.exp_pos _)
  rw [show -(1/50:ℝ)*(N/2) = -N/100 by ring]
  linarith only [Real.exp_pos (-N/100)]

theorem site_kinetic (hn : 65536 ≤ N) (hx : Trajectory.Body.Safe β J M x)
    (hm : N ≤ M) : ‖kinetic x‖ ≤ 1/256 :=
  hx.small.trans (one_div_le_one_div_of_le (by norm_num)
    (Real.le_sqrt_of_sq_le (by linarith only [hn,hm])))

theorem site_kinetic_shift (hx : ‖kinetic x‖ ≤ 1/256) (hb : β ≤ 1/100000000)
    (hd : ∀ i j, |G x i j - G z i j| ≤ β/256) : ‖kinetic z‖ ≤ 1/8 := by
  apply Trajectory.Body.norm_kinetic (by norm_num)
  intro i j
  have hh : |G z i j - G x i j| ≤ β/256 := by rw [abs_sub_comm]; exact hd i j
  exact (abs_sub_le _ (G x i j) _).trans ((add_le_add hh (cube x hx i j)).trans
    (by linarith only [hb]))

theorem site_actual (hn : 65536 ≤ N) (hx : Trajectory.Body.Safe β J (-w.1) w.2.1)
    (hl : A ≤ -w.1) (hu : -w.1 ≤ (⌊A⌋₊:ℝ)+1) (hm : N ≤ -w.1) (ht : g.Shot (-N/100))
    (hG : matrixCube (g.scanMatrix (-w.1) w.2.1 (-N/100)) (1/128))
    (hp : 1/(4*N) ≤ g.scanVar (-w.1) w.2.1 (-N/100)) :
    g.Differentiated N w := by
  have h₀ := (g.grid.logPoint_mono (Nat.zero_le _)).trans ht.arc.1
  have h₁ := ht.arc.2.trans (g.grid.log_terminal _)
  have hk := (site_kinetic hn hx hm).trans_lt (by norm_num : (1:ℝ)/256 < 1/8)
  have hN : 0 < N := by linarith only [hn]
  exact g.frozen_actual hx hl hu h₀ h₁ hk (fun i j => (hG i j).trans (by norm_num))
    (lt_of_lt_of_le (by positivity) hp)

end Gauge
end Critical.Shield.Method.Vary
