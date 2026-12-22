import Critical.TransitLensMotion
import Critical.TransitSeedLaws

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLensRegularInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


theorem Gauge.test_index (g : Gauge W φ m B A) (h : Seed.View.Charges q A Z) :
    g.grid.firstFace (-Critical.Budget.a*Z) ≤ g.grid.k ∧
    -Critical.Budget.a*Z ∈ g.grid.arc (g.grid.firstFace (-Critical.Budget.a*Z)) := by
  have hp := g.border g 0 le_rfl (Nat.lt_floor_add_one _).le
  have h₀ : g.grid.logPoint 0 ≤ -A := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    have he := Real.log_le_log (Real.sqrt_pos.mpr (g.grid.pos 0))
      (Real.sqrt_le_sqrt (g.grid.start.trans_le hp.top))
    rwa [Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp] at he
  have h₁ : g.grid.logPoint g.grid.k = -β*A := final_radius (g.sample 0)
  obtain ⟨hl,hh,hu⟩ := Seed.View.interval h
  exact g.grid.first_spec (h₀.trans hl) ((hh.trans hu).trans_eq h₁.symm)

theorem test_regular (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) (hb : β ≤ 1/100000000) :
    ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z), ∀ {n : ℕ} {L A : ℝ},
      ∀ g : Gauge W φ m B A, ⌊A⌋₊ = n → N ≤ A → ∀ w : Input, A ≤ -w.1 →
      Site W φ m B J R N L n w → ∀ f, Controlled Z f → NearLip (g.test Z f) w := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (Gauge.rooms W φ m B J R)
  filter_upwards [Seed.View.charges q hb,eventually_ge_atTop T] with Z hz ht N hN
  intro n L A g he ha w hw hs f hf
  have hA := hz A ⟨hN.1.trans ha,by linarith only [hw,hs.top,hs.short,hN.2]⟩
  obtain ⟨hj,hy⟩ := g.test_index hA
  obtain ⟨C,hC,hc⟩ := g.test_change hj hy
  refine ⟨C+1,by positivity,{u | g.Room u},hT N (ht.trans hN.1) g he ha w hw hs,?_⟩
  intro a h₁ b h₂
  exact (hc h₁ h₂ f hf).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) dist_nonneg)

end Critical.Shield.Method.Vary
