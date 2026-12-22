import Critical.MeterBoundaryVariance
import Critical.MeterBoundaryMode
import Critical.MeterBoundaryValues

/-! Simultaneous control of all ten entries and the scalar variance at every integer crossing. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalCrossReadingsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 155000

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

open Trajectory (NearLip LocalRay)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge
open TwoLoop.Return.Difference

private theorem difference_cost {f g : Grid 4 → ℝ} {D : ℝ} (i j : Fin 4)
    (h₀ : |f 0 - g 0| ≤ 4*D)
    (h₁ : |f (direction i j) - g (direction i j)| ≤ 4*D)
    (h₂ : |f (-(direction i j)) - g (-(direction i j))| ≤ 4*D) :
    |TwoLoop.Physical.diff f i j - TwoLoop.Physical.diff g i j| ≤ 8*D := by
  have hp := zero_lt_one.trans_le unit_range.1
  unfold TwoLoop.Physical.diff
  dsimp only
  rw [← sub_div,abs_div,abs_of_pos hp]
  refine (div_le_self (abs_nonneg _) unit_range.1).trans ?_
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂]

private theorem mode_discount (hβ : 0 < β) :
    ∀ᶠ N in atTop, 8*Real.exp (-(β*N)/60) ≤ Real.exp (-(β/240*N)) := by
  filter_upwards [Reset.eventually_poly (show 0 < β/60-β/240 by linarith) 0 8] with N h
  rw [pow_zero,mul_one] at h
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem boundary_values (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m)
    (hR : 40 ≤ R) (hU : 12*R ≤ rates.height φ β J)
    (hG : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hsc : Shield.Spatial.ScarceAt W φ m 2 B J (rates.height φ β J))
    (hg : ∀ᶠ N in atTop, Gain W φ m B J (2*R) (rates.height φ β J) N r) :
    ∀ᶠ N in atTop, BoundaryValues W φ m B J R N (Real.exp (-(β/240*N))) := by
  have hv := Reset.available hG hsc hg
  obtain ⟨C,h₄⟩ := fourth_on_strip W φ m J hb hβ d rates
  have hh : ∀ᶠ N in atTop, FourthAt W φ m B J (2*R) N C := by
    filter_upwards [h₄,hg] with N hn hn'
    exact hn hn'
  have hvar := boundary_variance hb hβ hR (by linarith only [hR,hU]) hv hh
  have mode (k : Grid 4) := boundary_mode k hb hβ hR hU hv hsc
  have hp : ∀ᶠ N in atTop, ∀ i j,
      BoundaryMode W φ m B J R N (4*Real.exp (-(β*N)/60)) (direction i j) ∧
      BoundaryMode W φ m B J R N (4*Real.exp (-(β*N)/60)) (-(direction i j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (mode (direction i j)).and (mode (-(direction i j)))
  filter_upwards [hvar,hp,mode 0,mode_discount q.beta] with N hv hp hz he
  intro A M L s v x hA hM hL hu hx hs
  refine ⟨hv s v hA hM hL hu hx hs,fun i j => ?_⟩
  exact (difference_cost i j (hz s v hA hM hL hu hx hs)
    ((hp i j).1 s v hA hM hL hu hx hs) ((hp i j).2 s v hA hM hL hu hx hs)).trans he

end Gauge
end Critical.Shield.Method.Vary
