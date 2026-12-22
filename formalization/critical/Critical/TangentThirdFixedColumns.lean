import Critical.TangentThirdFixedExcess

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovFireInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovFireTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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



open Room Shot Outer.Modulation
variable (h : s.Room w)
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

def Early (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (v : Input) (t : ℝ) :=
  let b := h.contact hj hy
  ∃ χ : I → I → (ℕ → Ω) → ℂ,
    (∀ a k, InFourth (Seed.product P) (χ a k)) ∧
    (∀ a k, Paid (Seed.product P) (fun z =>
      ‖(h.safe j).indicator (fun z => variation b (h.earlierJet j v z) z (e a) (e k)) z -
        χ a k z‖^2) (Real.exp (-100*A)^2)) ∧
    Tangent.Cubic.Price b.S (t^(-240:ℤ)) (assembled (Seed.product P) b.field χ)

theorem fixed_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    let Z := fun v => Early h r.bound r.arc v (root N)
    Z lengthMove ∧ Z (scalarMove σ) ∧ Z (noiseMove w) ∧
      ∀ u : MatrixData, ‖u‖ ≤ 1 → Z (kineticMove u) := by
  obtain ⟨U,hU,h₀⟩ := price_envelope W φ m B J
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((allowance_length q.beta).and
    ((allowance_poly q.beta  ((4*U+2)*(Real.exp 1)^2) 1).and
      (allowance_poly q.beta (fixedPrice q B) 1)))
  obtain ⟨V,hV⟩ := eventually_atTop.mp
    ((allowance_poly q.beta (B*(Real.exp 1)^2) 1).and
    (allowance_poly q.beta ((q.setup.potential+1)*startFactor B) 1))
  filter_upwards [third_velocity W φ m hprof B J hu,h₀,eventually_ge_atTop D,
    velocity_allowance W φ m B,eventually_ge_atTop V] with N hn hl hh ht hV'
  intro A θ s w hw p hp h r σ j ha hs Z
  let b := h.contact r.bound r.arc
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
  constructor
  · obtain ⟨χ,hχ,heq',hf⟩ := h₃
    refine ⟨χ,hχ,fun i k => ?_,hf⟩
    have hi : j < s.grid.k := Shot.initial_index p hu s
    apply (h.pay_slot_excess i k hw p r.bound r.arc heq (by linarith only [hu]) hx.big hr
      (ht s p j hi ((s.grid.onArc r.bound r.arc).before.trans_eq heq)) he h₂).mono
    filter_upwards [heq' i k] with z hz
    rw [hz]
  obtain ⟨hm₀,hm₁⟩ := hV _ (hV'.trans p.low)
  rw [pow_one] at hm₀ hm₁
  obtain ⟨hz₁,hz₂,hz₃⟩ := h.basic_quiet hp p hx.unit hm₀ hm₁ r.bound
  have hc := hn hw p hp ha hsafe (Set.Subset.refl _)
    (hs.trans (Real.exp_le_exp.mpr (by linarith only [s.pos] : -100*A ≤ -64*A)))
  have hq (v : Input) (hh : h.quiet σ j v) : Z v := by
    obtain ⟨χ,hχ,heq',hf⟩ := hc v hh
    refine ⟨χ,hχ,fun i k => ⟨fun _ => 0,integrable_const _,?_,?_⟩,hf⟩
    · rw [integral_zero]
      exact sq_nonneg _
    filter_upwards [heq' i k] with z hz
    simp only [hz,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),abs_zero,le_refl]
  exact ⟨hq _ hz₁,hq _ hz₂,fun u hu => hq _ (hz₃ u hu)⟩

end Gauge
end Critical.Shield.Method.Vary
