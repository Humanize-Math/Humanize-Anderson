import Critical.TransitMidLength
import Critical.TransitFreezeSquare
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMidBaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Seed.View RealAxis.HeatSymbol

structure MidSetup (s : Gauge W φ m B A) (X Z : ℝ) : Prop extends s.Large X A where
  middle : Middle q A Z
  screen_mid : time (-(-Critical.Budget.a*Z)) ≤ β
  damping_mid : ((Lens.dampRate Z)⁻¹)^2 ≤ X

theorem midway_setup (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hb : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ s : Gauge W φ m B N, s.MidSetup (Real.exp (2*N)) (midway β N) := by
  have ht : Tendsto (midway β) atTop atTop :=
    (tendsto_id : Tendsto (fun u : ℝ => u) atTop atTop).const_mul_atTop
      (show 0 < 100000000*β by have := q.beta; positivity)
  filter_upwards [large_tests W φ m B hb,middle q hb,
    ht.eventually (eventually_ge_atTop (-100*Real.log β))] with N hL hm hh s
  refine ⟨hL _ ⟨le_rfl,by linarith only [s.pos]⟩ s,hm,?_,?_⟩
  · refine le_trans ?_ (Real.exp_log q.beta).le
    rw [time,← Real.exp_nat_mul,Real.exp_le_exp]
    unfold Critical.Budget.a
    push_cast
    linarith only [hh,hm.pos]
  rw [Lens.dampRate,← Real.exp_neg,← Real.exp_nat_mul,Real.exp_le_exp]
  unfold Critical.Budget.tau Critical.Budget.a
  push_cast
  linarith only [hm.pos,hm.low]

theorem MidSetup.shot {X : ℝ} (h : s.MidSetup X Z) :
    Nonempty (s.Shot (-Critical.Budget.a*Z)) := by
  obtain ⟨hk,hy⟩ := s.test_index h.charges
  have hl := (s.grid.logPoint_mono (Nat.zero_le _)).trans hy.1
  have hu : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he : -Critical.Budget.a*A ≤ -Critical.Budget.a*Z :=
    mul_le_mul_of_nonpos_left h.middle.low (by norm_num [Critical.Budget.a])
  have hi := h.middle.interval
  obtain ⟨h₁,h₂⟩ := s.grid.first_spec (hl.trans he) ((hi.2.1.trans hi.2.2).trans_eq hu.symm)
  exact ⟨⟨h₁,h₂⟩⟩

end Gauge
end Critical.Shield.Method.Vary
