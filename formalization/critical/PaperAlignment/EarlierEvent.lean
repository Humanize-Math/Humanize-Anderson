import PaperAlignment.EarlierPhysical
import Critical.SpatialRestartEnsemble

/-! Common two-sample selection with the same Lᵖ error and
the explicit restart integral for the older part of the row. -/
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

theorem survey_past {E : Set (ℕ → Ω)} {u χ c : ℝ}
    (hs : d.DecisionSignals) (h : d.FrozenSurvey (k+1) f n u χ c E)
    (hf : p ≤ f+2+2*(4*n)) {z} (hz : z ∉ E) :
    Cloud.CompactPast s.grid (fun r => (h₀).mask r z) (ind (k+1)) n p A := by
  intro j hj hj' x
  obtain ⟨U,hU,hu⟩ := h.compact z hz j hj hj' x
  refine ⟨U,hU,?_⟩
  intro v hv ht b hb hm
  change (h₀).mask v z b ≠ 0 at hm
  rw [hs.mask (hv.trans hj') z] at hm
  exact hu v hv (ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (d.fit.positive.le.trans d.fit.low) hf) (s.grid.pos _).le)) b hb hm

def EarlierPairEstimate (hk : k < endIndex) (X : TangentV) (Z : ℝ) (n : ℕ)
    (R γ : ℝ) (Y : (ℕ → Ω) → ℝ) (x : UnitTorus) (z z' : ℕ → Ω) :=
  let r := lagRange θ (chosenPower Z) n
  ∃ a : Fin (2*n+1), let i := candidate θ (chosenPower Z) k a
    ∃ hi : i ≤ k, R/(⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) n) ≤ rad i ∧
    rad i ≤ R/(⌊A⌋₊:ℝ)^Z ∧ k-r ≤ i ∧
    ∀ v, v = z ∨ v = z' →
      (h₀).Vacant v x (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)) ∧
      d.DeepVacant hk.le hi v x ∧
      ‖d.normalizedRow hk X x v‖ ≤
        ‖(d.oldIntegral hk.le hi X x v - d.cubeProbe hk.le x (d.oldMean hk.le X)) /
          scaling w A (r₀) X‖ + Y v +
          Real.exp (4*γ*A) * ‖d.hitSum hk.le X (k-r) (r+4) x v‖

theorem earlier_event (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M K₂ : ℝ) (hγ : 0 < γ) (hp : p ≠ 0) :
    ∀ᶠ A in atTop, ∀ {N θ C J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → w ∈ Plate β J A → (k:ℝ) ≤ A → 1024 ≤ N^θ →
      d.NoiseAgrees k → d.EnergyRow hk.le (Real.exp (γ*A)) → d.DecisionSignals →
      ∀ {f n : ℕ} {u χ c : ℝ} {F : Set (ℕ → Ω)}, d.FrozenSurvey (k+1) f n u χ c F →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A)) +
        Real.exp (-256*((c+11)*A)) ∧
        ∀ (Z : ℝ), historyDepth θ (chosenPower Z) n ≤ f+2+2*(4*n) → ∀ X : TangentV,
        ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ p Y (Real.exp (-K₂*A)) ∧ ∀ x,
        ∀ᵐ z ∂ν₀, ∀ᵐ z' ∂ν₀, z ∉ E → z' ∉ E →
        ∀ R, Tangent.Radii.radius N A θ k ≤ R → R ≤ Tangent.Radii.radius N A θ (k+1) →
        (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) n+2)*Tangent.Radii.radius N A θ 0 ≤ R →
        d.EarlierPairEstimate hk X Z n R γ Y x z z' := by
  filter_upwards [earlier_response W φ m B M K₂ hγ hp,eventually_ge_atTop (10:ℝ)]
    with A he ha
  intro N θ C J s w d k hk g hw hl hwide ha' hq hd f n u χ c F h
  obtain ⟨E,hE,hf,hb⟩ := he d hk g hw hl ha' hq
  refine ⟨E ∪ F,hE.union h.measurable,
    (measureReal_union_le _ _).trans (add_le_add hf h.tail),?_⟩
  intro Z hZ X
  obtain ⟨Y,hY,hy⟩ := hb Z n X
  refine ⟨Y,hY,?_⟩
  intro x
  filter_upwards [hy x] with z h₁
  filter_upwards [hy x] with z' h₂ hz hz' R hR hR' hs
  obtain ⟨a,hi,hL,hU,hk',hh⟩ := d.earlier_report g hk ha hR hR' hs x le_rfl
    (d.survey_past hd h hZ (fun h => hz (.inr h)))
    (d.survey_past hd h hZ (fun h => hz' (.inr h)))
  refine ⟨a,hi,hL,hU,hk',?_⟩
  intro v hv
  obtain ⟨h₃,h₄⟩ := hh v hv
  refine ⟨h₃,d.deep_of_common g hk hwide hi le_rfl h₃,?_⟩
  rw [←(h₄ X).1]
  rcases hv with rfl|rfl
  · exact h₁ (fun h => hz (.inl h)) _ hk' hi
  · exact h₂ (fun h => hz' (.inl h)) _ hk' hi

#print axioms earlier_event

end Board
end Gauge
end Critical.Shield.Method.Vary