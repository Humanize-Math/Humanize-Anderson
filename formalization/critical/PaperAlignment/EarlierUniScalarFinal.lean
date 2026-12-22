import PaperAlignment.EarlierUniJunction
import PaperAlignment.EarlierUniScalarMatch
import PaperAlignment.EarlierUniScalarBudget

/-! Initial directions and both restart regimes with the original multiplier and scalar velocity. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniScalarFinalUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- On the physical continuation interval every admissible scalar state
has one deterministic pair and one family of signed restart kernels. The
five initial estimates and both transport regimes apply to every quadruple
of real velocities. The choice of polynomial degree precedes the requested
accuracy at the initial scale. -/
theorem T_scalar_init_earlier {ρ : ℕ} (hρ : ρ ≠ 0) (K₂ : ℝ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {H : ℝ} (hH : 0 ≤ H) {Hₘ : ℝ} (hHₘ : 0 < Hₘ) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup)
        (K : ℝ) (a : EarlierDrift) (δ₀ : ℝ) (c : ℕ → ℝ), 0 < δ₀ ∧ (∀ n, 0 ≤ c n) ∧ H ≤ historyExponent m ∧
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
          (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+2+60)*A)) ∧
          d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
          ∃ (Λ Λ' : Set (ℕ → Ω)) (Y : (ℕ → Ω) → ℝ),
          MeasurableSet Λ ∧ (ν₀).real Λ ≤ 2*Real.exp (-H*A) ∧
          MeasurableSet Λ' ∧ (ν₀).real Λ' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          Bound ν₀ ρ Y (bareCost q A ((f+2)*2+4) (((f+2)*2+4)*l)) ∧
          (∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ) (e : s.Shot y),
           Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
           Real.exp y ≤ (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 →
           d.BriefBare e hσ Λ n₀ Y ∧
           ∀ l μ t u : ℝ,
             let X := Amplitude.startTrial r c₀ G d₀ a₁ b₁ l μ t u
             let H := Amplitude.startSize G (N^(-1/50:ℝ)) l μ t u
             d.UniInitial e hσ ρ (cP+1) X Λ Λ' H γ η D₀ K₂) ∧
          ∃ D D' D'' : Set (ℕ → Ω),
          MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
          MeasurableSet D' ∧ (ν₀).real D' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          MeasurableSet D'' ∧ (ν₀).real D'' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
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
              d.UniClipCommon hk e X uσ g a n cP Z δ₀ (c n) D D' err ∧
              d.UniClipTwins hk e X hσ uσ g b₀ a g₁ n cP Z (c n) B₀ δ₀ δ χ D₅
                D D' D'' err := by
  have hb : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1 :=
    nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one)
  filter_upwards [T_init_earlier hρ (K₂+1) W φ hH,hb,uni_history_capacity H] with β hβ hb hcap
  filter_upwards [hβ] with B hB
  obtain ⟨q,m,K,a,δ₀,c,hδ₀,hc,hδ,h⟩ := hB
  refine ⟨q,m,K,a,δ₀,c,hδ₀,hc,(by linarith only [hcap q m hδ,hH]),?_⟩
  filter_upwards [h] with R h
  obtain ⟨J,h,hJ⟩ := (h.and (eventually_ge_atTop (Hₘ+1))).exists
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with C h hC
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with Λ₁ h hΛ
  obtain ⟨n,n₀,l,h⟩ := h
  refine ⟨n,n₀,l,?_⟩
  intro θ hθ hθ' M hM Z hZ f
  obtain ⟨hf,h⟩ := h hθ hθ' hM Z hZ
  refine ⟨hf,?_⟩
  intro σ hσ uσ
  obtain ⟨g,b₀,g₁,δ,χ,B₀,D₅,hδ,hχ,hB₀,hD₅,j,D₀,γ,η,hD₀,hγ,hη,cP,h⟩ := h hσ uσ
  refine ⟨g,b₀,g₁,δ,χ,B₀,D₅,hδ,hχ,hB₀,hD₅,j,D₀,γ,η,hD₀,hγ,hη,cP,?_⟩
  intro ε hε
  obtain ⟨N₀,hwindow⟩ := eventually_atTop.1 (Amplitude.scalar_first_window hHₘ hε.1)
  filter_upwards [h ε hε.1,eventually_ge_atTop (N₀+1),eventually_ge_atTop (128*J+1)] with A h hl hj
  obtain ⟨hpoly,s,h⟩ := h
  refine ⟨hpoly,s,?_⟩
  intro c₀ Q d₀ hw x₀ hrun N
  have hn : N₀ ≤ N := by unfold N; linarith only [hl,Nat.lt_floor_add_one A]
  have hnj : 128*J < N := by unfold N; linarith only [hj,Nat.lt_floor_add_one A]
  have hwin := hwindow N hn
  have hN : 6 ≤ N := by linarith only [hwin.1]
  have hN₀ : 0 ≤ N := by linarith only [hN]
  have hx := hw.valid hwin.1 hb hHₘ hJ hnj
  obtain ⟨d,hinit,hgood,hs,Λ,Λ',Y,hΛ₀,hΛ',hΛ₁,hΛ₂,hY,hbare,
    D,D',D'',hD,h₁,hD',h₂,hD'',h₃,hlong⟩ := h hx hrun
  obtain ⟨a₁,b₁,hstart⟩ := scalar_start_match hw hHₘ hwin hC hΛ hε.2
    (d.earlier_board_strength hx).2.2 d hinit
  refine ⟨d,a₁,b₁,hstart,hgood,hs,Λ,Λ',Y,hΛ₀,hΛ',hΛ₁,hΛ₂,hY,?_,
    D,D',D'',hD,h₁,hD',h₂,hD'',h₃,?_⟩
  · intro k hk y e hr hu hshort
    obtain ⟨h₁,h₂⟩ := hbare hk y e hr hu hshort
    refine ⟨h₁,?_⟩
    intro l μ t u X H
    let x := Amplitude.startScalars (Tangent.Radii.radius N A θ 0) c₀ (Real.sqrt Q) d₀ l μ t u
    have hc := (hstart.2.2.2.2.2.2.2 l μ t u).1
    have hpos : 0 ≤ H := by change 0 ≤ Amplitude.startSize (Real.sqrt Q) (N^(-1/50:ℝ)) l μ t u; unfold Amplitude.startSize; positivity
    exact scalar_initial_trial hN hc hpos (h₂ hstart.1 hstart.2.1 x)
  intro k hk y hr hu hlarge
  obtain ⟨hshot,he⟩ := hlong hk y hr hu hlarge
  refine ⟨hshot,?_⟩
  intro e l μ t u X H
  let x := Amplitude.startScalars (Tangent.Radii.radius N A θ 0) c₀ (Real.sqrt Q) d₀ l μ t u
  obtain ⟨err,he₁,he₂,h₄,h₅⟩ := he e hstart.1 hstart.2.1 x
  have hc := (hstart.2.2.2.2.2.2.2 l μ t u).1
  have hpos : 0 ≤ H := by change 0 ≤ Amplitude.startSize (Real.sqrt Q) (N^(-1/50:ℝ)) l μ t u; unfold Amplitude.startSize; positivity
  have hprice := scalar_exp_trial (K₂:=K₂) hN hc hpos
  exact ⟨err,he₁.mono hprice,fun b U => (he₂ b U).mono hprice,h₄,h₅⟩

#print axioms T_scalar_init_earlier


end Board
end Gauge
end Critical.Shield.Method.Vary
end