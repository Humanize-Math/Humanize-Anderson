import PaperAlignment.EarlierBatch
import Critical.SpatialRestartCross

/-! The spatial truncation on the actual physical row. The real
exponent Z is the separation exponent in T:earlier. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
variable {γ Z : ℝ} {D : ℕ}

theorem earlier_response (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M K₂ : ℝ) (hγ : 0 < γ) (hp : p ≠ 0) :
    ∀ᶠ A in atTop, ∀ {N θ C J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → w ∈ Plate β J A → (k:ℝ) ≤ A →
      d.NoiseAgrees k → d.EnergyRow hk.le (Real.exp (γ*A)) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A)) ∧
        ∀ (Z : ℝ) (n : ℕ) (X : TangentV), let r := lagRange θ (chosenPower Z) n
        ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ p Y (Real.exp (-K₂*A)) ∧ ∀ x,
        ∀ᵐ z ∂ν₀, z ∉ E → ∀ i ≥ k-r, ∀ hi : i ≤ k,
        ‖d.normalizedRow hk X x z‖ ≤ ‖d.earlierSlice hk.le hi X x z‖ +
        Y z + Real.exp (4*γ*A) * ‖d.hitSum hk.le X (k-r) (r+4) x z‖ := by
  filter_upwards [short_rate (K₂+23) W φ m B M hγ,annularGain_large p,
    channels_ready W φ m B,eventually_ge_atTop (2*φ.radius),eventually_ge_atTop m.d.φ.radius]
    with A hs ha hc hφ hm
  intro N θ C J s w d k hk hr hw hl ha' he
  obtain ⟨E,hE,hf,hb⟩ := hs d hk.le (hc d hw.1) ha' he
  refine ⟨E,hE,hf,?_⟩
  intro Z n X r
  have hg := d.wide_guard hk.le hr hw hl hφ hm (le_refl (r+4)) (by omega : k ≤ k-r+r)
  exact d.remote_batch hk X hp ha (Real.exp_pos _).le (hb hg X)

theorem earlier_report (g : Regime C N θ) (hk : k < endIndex)
    (hA : 10 ≤ A) (hl : rad k ≤ R) (hu : R ≤ rad (k+1))
    (hs : (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) n+2)*r₀ ≤ R) (x : UnitTorus)
    {z z' : ℕ → Ω} {F : ℝ} (hF : A ≤ F)
    (hz : Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
      (ind (k+1)) n (historyDepth θ (chosenPower Z) n) F)
    (hz' : Cloud.CompactPast s.grid (fun r => (h₀).mask r z')
      (ind (k+1)) n (historyDepth θ (chosenPower Z) n) F) :
    ∃ a : Fin (2*n+1), let i := candidate θ (chosenPower Z) k a
      ∃ hi : i ≤ k, R/(⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) n) ≤ rad i ∧
      rad i ≤ R/(⌊A⌋₊:ℝ)^Z ∧ k-lagRange θ (chosenPower Z) n ≤ i ∧
      ∀ v, v = z ∨ v = z' →
        (h₀).Vacant v x (F^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)) ∧
        ∀ X : TangentV,
          d.earlierSlice hk.le hi X x v =
            (d.oldIntegral hk.le hi X x v - d.cubeProbe hk.le x (d.oldMean hk.le X)) /
              scaling w A (r₀) X ∧
          ∀ y, Reading.report (d.site hk.le).positive (d.current hk.le (hi.trans hk.le) X v) y =
            d.oldPulse hk.le hi X v y - d.oldDifference hk.le hi X v y := by
  obtain ⟨a,h₁,h₂,h₃,_,h₄⟩ := d.common_boundary g hk hA hF hl hu hs x hz hz'
  refine ⟨a,candidate_le _,h₁,h₂,by omega,?_⟩
  intro v hv
  exact ⟨h₄ _ hv, fun X => ⟨d.earlier_formula hk.le _ X x v,d.old_report hk.le _ X v⟩⟩

#print axioms earlier_response
#print axioms earlier_report

end Board
end Gauge
end Critical.Shield.Method.Vary