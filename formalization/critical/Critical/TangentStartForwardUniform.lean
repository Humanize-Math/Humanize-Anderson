import Critical.TangentStartForwardRate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchForwardUniformInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchForwardUniformTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


open scoped ENNReal

theorem Flight.columns (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hk : blockPrice R ≤ K)
    (ha : |a| ≤ h.data.g/t^2) (hb : |b/h.data.g| ≤ h.data.g/t^2) :
    Columns (p.firstNorm h σ) a b h.data.g (K*(h.data.g/t^2)) K := by
  obtain ⟨-,-,h₁,h₂,h₃⟩ := block_price (zero_le_one.trans r.trial.regular.big)
  exact ⟨p.initial_cost h hw (r.finite hw),((r.move hw ha hb).price.trans
      (mul_le_mul_of_nonneg_right hk ((abs_nonneg _).trans ha))),
    (r.mass hw).price.trans (h₁.trans hk),(r.variance hw).price.trans (h₂.trans hk),
    fun u => (r.tensor hw u).price.trans
      (mul_le_mul_of_nonneg_right (h₃.trans hk) (norm_nonneg _))⟩

theorem first_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∃ D : ℝ, 0 < D ∧ ∀ {K : ℝ}, D ≤ K → ∀ᶠ N in atTop,
    ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let g := w.2.1.2.1
    let ℓ := stretch N A θ (-w.1)
    h.Activation j (Real.exp (-β*A)) →
      (∀ X, r.blockNorm h σ X 0 ≠ ⊤) ∧
      ∀ a b, |a| ≤ 2*K*(g*ℓ^2)^2 → |b| ≤ (2+K)*(g^2)^2 →
      Columns (r.firstNorm h σ) a b g (K*(g*N^(-1/50:ℝ))) K := by
  obtain ⟨d⟩ := jet_split φ
  obtain ⟨C,R,hC,hR,he⟩ := flight_ready W φ m B J hu d
  refine ⟨blockPrice R,(block_price (zero_le_one.trans (hC.trans hR))).1,?_⟩
  intro K hk
  filter_upwards [he,grows.eventually (eventually_ge_atTop (1024*K))] with N hf ht
  intro A θ s w hw p hp h r σ j g ℓ ha
  obtain ⟨hh,hs⟩ := hf h p hp ha
  refine ⟨hh.finite hw,?_⟩
  intro a b hm hn
  have hg : h.data.g = g := (values h.pos w.2.1 h.inside).2.1
  rw [← hg] at hm hn ⊢
  obtain ⟨h₁,h₂⟩ := matched_rates hs ht hm hn
  rw [← Tangent.Origin.square (zero_lt_one.trans p.positive),← div_eq_mul_inv]
  exact hh.columns hw hk h₁ h₂
end Shot
end Gauge
end Critical.Shield.Method.Vary
