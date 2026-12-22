import Critical.OriginVelocityPlate
import Critical.OriginVelocitySafe

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovMovesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovMovesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f g : H}


namespace Room
open Outer.Modulation Shot
open Alarm.OffBall.Collar
variable (h : s.Room w)



def quiet (σ : ℝ) (j : ℕ) (v : Input) :=
  ∀ᵐ z ∂(ν₀).restrict (h.safe j), σ^2*h.weightAt v z ≤ allowance β A

theorem basic_quiet (hw : w ∈ Plate β J A) (p : Fit N A θ)
    (hx : allowance β A ≥ 1)
    (hb : B*(Real.exp 1)^2 * A ≤ allowance β A)
    (hr : ((q.setup.potential+1)*startFactor B)*A ≤ allowance β A)
    (hj : j ≤ s.grid.k) :
    let σ := Tangent.Radii.radius N A θ 0
    h.quiet σ j (scalarMove σ) ∧ h.quiet σ j (noiseMove w) ∧
      ∀ u : MatrixData, ‖u‖ ≤ 1 → h.quiet σ j (kineticMove u) := by
  intro σ
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have he := h.data.i.positive
  have hc := (s.start 0).hb
  refine ⟨.of_forall fun z => ?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (scalar_weight h σ z) (sq_nonneg _)).trans
      (by rw [mul_one_div,div_self (by positivity)]; exact hx)
  · filter_upwards [ae_restrict_mem (h.safe_meas hj)] with z hz
    refine (mul_le_mul_of_nonneg_left (h.noise_weight z (h.safe_good hz).1) (sq_nonneg _)).trans ?_
    have h₀ : root N^2 ≤ A := by
      have hh := zero_lt_one.trans p.positive
      have ht : 1 ≤ root N := Real.one_le_rpow p.positive.le (by norm_num)
      exact (pow_le_pow_right₀ ht (by decide : 2 ≤ 100)).trans ((hundred hh).le.trans p.low)
    rw [show σ^2*(B/h.data.i.ε^2)=B*(σ^2/h.data.i.ε^2) by ring]
    exact (mul_le_mul_of_nonneg_left ((h.shot_ratio hw p).trans
      (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))) hc.le).trans (by rw [← mul_assoc];exact hb)
  intro u hu
  refine .of_forall fun z => ?_
  rw [matrix_weight]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (reserve_nn s) hu)
    (sq_nonneg _)).trans ?_
  rw [reserve,show σ^2*((q.setup.potential+1)/s.startTime) =
    (q.setup.potential+1)*(σ^2/s.startTime) by ring]
  exact (mul_le_mul_of_nonneg_left (radius_ratio s p) (by linarith only [q.setup.bound])).trans
    (by rw [← mul_assoc];exact hr)

end Room

open Room Shot
variable (h : s.Room w)

def smallChange (j : ℕ) (hj : j ≤ s.grid.k) (y : ℝ) (hy : y ∈ s.grid.arc j)
    (v : Input) (N : ℝ) :=
  let b := h.contact hj hy
  let V := (h.safe j).indicator (fun z => variation b (h.earlierJet j v z) z unitVector unitVector)
  SquareBound (ν₀) (Trajectory.centeredRead (Seed.product P) V) (root N^(-200:ℤ))

theorem velocity_three (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    let Z := fun v => smallChange h j r.bound _ r.arc v N
    Z (scalarMove σ) ∧ Z (noiseMove w) ∧ ∀ u : MatrixData, ‖u‖ ≤ 1 → Z (kineticMove u) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((allowance_length q.beta).and
    ((allowance_poly q.beta (B*(Real.exp 1)^2) 1).and
    (allowance_poly q.beta ((q.setup.potential+1)*startFactor B) 1)))
  filter_upwards [price_uniform W φ m hprof B J hu,eventually_ge_atTop U] with N hn hl
  intro A θ s w hw p hp h r σ j ha hs Z
  obtain ⟨hx,hb,hr⟩ := hU _ (hl.trans p.low)
  rw [pow_one] at hb hr
  obtain ⟨h₁,h₂,h₃⟩ := h.basic_quiet hp p hx.unit hb hr r.bound
  have ht := hn hw p hp ha (h.safe_meas r.bound) (Set.Subset.refl _)
    (hs.trans (Real.exp_le_exp.mpr (by linarith only [s.pos] : -100*A ≤ -64*A)))
  exact ⟨ht _ h₁, ht _ h₂, fun u hu => ht _ (h₃ u hu)⟩

end Gauge
end Critical.Shield.Method.Vary

