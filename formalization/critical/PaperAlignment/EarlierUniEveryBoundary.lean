import PaperAlignment.EarlierUniEveryPhysical
import PaperAlignment.EarlierUniRectEvent
import PaperAlignment.EarlierUniScalarBoundary

/-! Keep the conditional estimate and the deterministic common-input comparison with a common probability budget. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniEveryBoundaryUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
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


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
open Alarm.OffBall Alarm.Selection

/-- S works at every observation scale and for all velocities. For each fixed
observation scale and velocity, all entry locations and all positive
comparison radii in either regime use the same event, up to a marginal
null set. The estimate under the original local coupling is retained. -/
theorem T_every_boundary {ρ : ℕ} (hρ : ρ ≠ 0) (K₂ : ℝ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {H : ℝ} (hH : 0 ≤ H) {Hₘ : ℝ} (hHₘ : 0 < Hₘ) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup)
        (a : EarlierDrift) (δ₀ : ℝ) (c : ℕ → ℝ), 0 < δ₀ ∧ (∀ n, 0 ≤ c n) ∧ H ≤ historyExponent m ∧
      ∀ᶠ R in atTop, ∀ᶠ C in atTop, ∀ᶠ Λ₁ in atTop, ∃ n n₀ l : ℕ, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
      ∀ {M : ℝ}, 0 < M → ∀ Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n)
      Z < (f:ℝ) ∧ ∀ {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100), ∃ (g : BriefRule q hσ) (b₀ g₁ : EarlierDrift) (δ χ B₀ D₅ : ℝ),
        0 < δ ∧ 0 < χ ∧ 0 ≤ B₀ ∧ 1 ≤ D₅ ∧
        ∃ (j : ℕ) (D₀ γ η : ℝ), 1 ≤ D₀ ∧ 0 < γ ∧ 0 < η ∧
        ∃ cP : ℕ, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ᶠ A in atTop, UniPolynomial g b₀ a g₁ uσ (c n) B₀ A f j cP ∧
        ∃ s : Gauge W φ m B A,
          ∀ {c₀ Q d₀ : ℝ}, Amplitude.Working β Hₘ (⌊A⌋₊:ℝ) A c₀ Q d₀ →
          let x₀ := Amplitude.state c₀ Q d₀
          Through (s.sample x₀) P (-β*A) (2*R) →
          let N := (⌊A⌋₊:ℝ)
          ∃ d : Board s (-A,x₀,0) N θ M,
          let r := Tangent.Radii.radius N A θ 0
          let G := Real.sqrt Q
          ∃ a₁ b₁, d.ScalarStart C Λ₁ ε c₀ Q d₀ a₁ b₁ ∧
          ∃ (S : Set (ℕ → Ω)) (Y : (ℕ → Ω) → ℝ),
          MeasurableSet S ∧ S ⊆ d.good ∧ (ν₀).real Sᶜ ≤ Real.exp (-H*N) ∧
          Bound ν₀ ρ Y (bareCost q A ((f+2)*2+4) (((f+2)*2+4)*l)) ∧
          (∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ) (e : s.Shot y),
           Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
           Real.exp y ≤ (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 →
           d.BriefBare e hσ Sᶜ n₀ Y ∧
           ∀ l μ t u : ℝ,
             let X := Amplitude.startTrial r c₀ G d₀ a₁ b₁ l μ t u
             let H := Amplitude.startSize G (N^(-1/50:ℝ)) l μ t u
             d.UniInitial e hσ ρ (cP+1) X Sᶜ Sᶜ H γ η D₀ K₂ ∧
             d.PinnedBarePair e hσ ρ (cP+1) X S H η D₀ K₂ ∧
             d.RectBarePair e hσ ρ (cP+1) X S H η D₀ K₂) ∧
          ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          s.Shot y ∧ ∀ e : s.Shot y, ∀ l μ t u : ℝ,
            let X := Amplitude.startTrial r c₀ G d₀ a₁ b₁ l μ t u
            let H := Amplitude.startSize G (N^(-1/50:ℝ)) l μ t u
            ∃ err : (ℕ → Ω) → ℝ,
              Bound ν₀ ρ err (Real.exp (-K₂*N)*H) ∧
              (∀ (b : UnitTorus) (U : ℝ), Bound (twins W (testing U b)) ρ
                (fun v => err v.1 + err v.2) (Real.exp (-K₂*N)*H)) ∧
              d.UniSelected hk e X uσ g a n cP Z δ₀ (c n) S err ∧
              d.UniClipTwins hk e X hσ uσ g b₀ a g₁ n cP Z (c n) B₀ δ₀ δ χ D₅
                Sᶜ Sᶜ Sᶜ err ∧
              d.PinnedPointwise hk e X hσ uσ g b₀ a g₁ n cP Z (c n) B₀ δ₀ δ χ D₅ S err ∧
              d.RectPointwise hk e X hσ uσ g b₀ a g₁ n cP Z (c n) B₀ δ₀ δ χ D₅ S err := by
  filter_upwards [T_scalar_init_every hρ K₂ W φ (by linarith : 0 ≤ H+1) hHₘ] with β hβ
  filter_upwards [hβ] with B hB
  obtain ⟨q,m,K,a,δ₀,c,hδ₀,hc,hcap,h⟩ := hB
  refine ⟨q,m,a,δ₀,c,hδ₀,hc,(by linarith only [hcap]),?_⟩
  filter_upwards [h] with R h
  filter_upwards [h] with C h
  filter_upwards [h] with Λ₁ h
  obtain ⟨n,n₀,l,h⟩ := h
  refine ⟨n,n₀,l,?_⟩
  intro θ hθ hθ' M hM Z hZ f
  obtain ⟨hf,h⟩ := h hθ hθ' hM Z hZ
  refine ⟨hf,?_⟩
  intro σ hσ uσ
  obtain ⟨g,b₀,g₁,δ,χ,B₀,D₅,hδ,hχ,hB₀,hD₅,j,D₀,γ,η,hD₀,hγ,hη,cP,h⟩ := h hσ uσ
  refine ⟨g,b₀,g₁,δ,χ,B₀,D₅,hδ,hχ,hB₀,hD₅,j,D₀,γ,η,hD₀,hγ,hη,cP,?_⟩
  intro ε hε
  obtain ⟨N₀,hgrid⟩ := eventually_atTop.1 (Tangent.Radii.regime (le_refl (0:ℝ)) hθ hθ')
  filter_upwards [h ε hε,eventually_ge_atTop (16:ℝ),eventually_ge_atTop (N₀+1)] with A h hA hn
  obtain ⟨hpoly,s,h⟩ := h
  refine ⟨hpoly,s,?_⟩
  intro c₀ Q d₀ hw x₀ hrun N
  obtain ⟨d,a₁,b₁,hstart,hgood,hs,Λ,Λ',Y,hΛ₀,hΛ',hΛ₁,hΛ₂,hY,hbare,
    D,D',D'',hD,h₁,hD',h₂,hD'',h₃,hlong⟩ := h hw hrun
  let S := d.uniGood Λ Λ' D D' D''
  have hS := d.uni_good_measured hΛ₀ hΛ₁ hD hD' hD''
  have hN : N₀ ≤ N := by unfold N; linarith only [hn,Nat.lt_floor_add_one A]
  have hfinal : S ⊆ d.good := fun z hz => hz.1.1.1.1.1
  have hcost : (ν₀).real Sᶜ ≤ Real.exp (-H*N) := by
    refine (d.uni_good_cost hA hcap hH hgood hΛ' hΛ₂ h₁ h₂ h₃).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left d.fit.low (neg_nonpos.mpr hH))
  refine ⟨d,a₁,b₁,hstart,S,Y,hS,fun z hz => hz.1.1.1.1.1,hcost,hY,?_,?_⟩
  · intro k hk y e hr hu hshort
    obtain ⟨h₁,h₂⟩ := hbare hk y e hr hu hshort
    refine ⟨⟨?_,h₁.2⟩,?_⟩
    · intro z hz
      have hz' : z ∈ S := not_not.mp hz
      exact h₁.1 z hz'.1.1.1.1.2
    intro l μ t u X H
    have hs₀ := Shot.later_safe d.room.self_of_nhds ((d.shot_between hk hr hu).2.2.trans (d.level_le le_rfl hk (hgrid N hN)))
    have hsafe : S ⊆ d.room.self_of_nhds.safe (s.grid.firstFace y) := by
      intro z hz
      apply hs₀
      rw [← hs]
      exact hfinal hz
    exact rect_bare_pair hS hsafe (h₂ l μ t u)
  intro k hk y hr hu hlarge
  obtain ⟨hshot,he⟩ := hlong hk y hr hu hlarge
  refine ⟨hshot,?_⟩
  intro e l μ t u X H
  obtain ⟨err,he₁,he₂,h₄,h₅,h₆⟩ := he e l μ t u
  have hs₁ := uni_good_selection hS h₄
  have hs₂ := pinned_pointwise hS hfinal (pinned_good_twins h₅)
  exact ⟨err,he₁,he₂,hs₁,hs₂.1,hs₂.2,rect_pointwise hs₁ h₆⟩

#print axioms T_every_boundary


end Board
end Gauge
end Critical.Shield.Method.Vary
end