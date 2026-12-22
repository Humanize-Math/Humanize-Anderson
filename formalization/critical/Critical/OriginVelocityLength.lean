import Critical.OriginVelocityHot

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovLengthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovLengthTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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



theorem cap_weight (hp : w ∈ Plate β J A) (p : Fit N A θ)
    {U : ℝ} (hu : 0 < U)
    (ht : (4*U+2)*(Real.exp 1)^2 * A ≤ allowance β A) :
    Tangent.Radii.radius N A θ 0 ^ 2*(4*(U/h.data.i.ε^2)+2) ≤ allowance β A := by
  let σ := Tangent.Radii.radius N A θ 0
  have he := h.data.i.positive
  have he' : h.data.i.ε^2 ≤ 1 := pow_le_one₀ he.le h.data.i.small.le
  have h₀ : root N^2 ≤ A := by
    have hh := zero_lt_one.trans p.positive
    have hx : 1 ≤ root N := Real.one_le_rpow p.positive.le (by norm_num)
    exact (pow_le_pow_right₀ hx (by decide : 2 ≤ 100)).trans ((hundred hh).le.trans p.low)
  calc
    _ ≤ σ^2*(4*(U/h.data.i.ε^2)+2/h.data.i.ε^2) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (le_div_self (by norm_num) (by positivity) he')) (sq_nonneg _)
    _ = (4*U+2)*(σ^2/h.data.i.ε^2) := by ring
    _ ≤ (4*U+2)*((Real.exp 1)^2*A) :=
      mul_le_mul_of_nonneg_left ((h.shot_ratio hp p).trans
        (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))) (by positivity)
    _ ≤ _ := by rw [← mul_assoc];exact ht

end Room

open Room Shot
variable (h : s.Room w)


theorem velocity_length (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    let b := h.contact r.bound r.arc
    let V := (h.safe j).indicator (fun z =>
      variation b (h.earlierJet j lengthMove z) z unitVector unitVector)
    SquareBound (ν₀) (Trajectory.centeredRead (Seed.product P) V)
      (root N^(-200:ℤ)+2*Real.exp (-A)) := by
  obtain ⟨U,hU,h₀⟩ := price_envelope W φ m B J
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((allowance_length q.beta).and
    ((allowance_poly q.beta  ((4*U+2)*(Real.exp 1)^2) 1).and
      (allowance_poly q.beta (fixedPrice q B) 1)))
  filter_upwards [price_uniform W φ m hprof B J hu,h₀,eventually_ge_atTop D,
    velocity_allowance W φ m B] with N hn hl hh ht
  intro A θ s w hw p hp h r σ j ha hs b V
  obtain ⟨hx,hb,hr⟩ := hD _ (hh.trans p.low)
  rw [pow_one] at hb hr
  have hv : 0 < σ := p.pos (Nat.zero_le _)
  have heq : b.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hv]
  obtain ⟨Y,hm,hy,hu',hv'⟩ := hl h hp p
  have hsafe := h.safe_meas r.bound
  obtain ⟨S,hS,he,hp',h₁,h₂⟩ := h.price_split hsafe hs (p.positive.le.trans p.low)
    (by positivity) (h.cap_weight hp p hU hb) hm hy hu' hv'
  have h₃ := hn hw p hp ha hS he hp' lengthMove h₁
  obtain ⟨d⟩ := drive_exists hw lengthMove
  let a := h.readTape r.bound r.arc
  refine adjoin_centered (d.measured a hS unitVector unitVector)
    (d.measured a hsafe unitVector unitVector)
    (d.physical_eq hw r.bound r.arc hS he _ _)
    (d.physical_eq hw r.bound r.arc hsafe (Set.Subset.refl _) _ _)
    h₃ (Real.exp_pos _).le ?_
  have hi : j < s.grid.k := Shot.initial_index p hu s
  exact h.pay_excess hw p r.bound r.arc heq (by linarith only [hu]) hx.big hr
    (ht s p j hi ((s.grid.onArc r.bound r.arc).before.trans_eq heq)) he h₂

end Gauge
end Critical.Shield.Method.Vary

