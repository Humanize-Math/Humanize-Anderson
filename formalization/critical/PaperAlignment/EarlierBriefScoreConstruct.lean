import PaperAlignment.EarlierBriefScorePhysical

/-! Both deterministic coefficient maps for the tested earlier part, on the constructed physical board. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefScoreConstructUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- A common boundary for two samples carries both signed outer and signed
active score kernels valid for all boundary operators. Each pre-change test
retains its exact triangular dependence on the preceding physical updates.
The positive bound for the full earlier part uses polynomially many cells. -/
theorem T_earlier_score_transport (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup)
        (K : ℝ) (a : EarlierDrift) (c : ℕ → ℝ), (∀ n, 0 ≤ c n) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
      ∀ {M : ℝ}, 0 < M → ∀ Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n)
      Z < (f:ℝ) ∧ ∀ {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100), ∃ g : BriefRule q hσ,
        ∀ᶠ A in atTop, ∃ s : Gauge W φ m B A,
          ∀ {x₀ : State}, Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          let N := (⌊A⌋₊:ℝ)
          ∃ d : Board s (-A,x₀,0) N θ M,
          d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
          ∃ D D' : Set (ℕ → Ω),
          MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
          MeasurableSet D' ∧ (ν₀).real D' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∃ e : s.Shot y, ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
            let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
            let H := trialInput x₀.2.1 (⌊A⌋₊:ℝ) x
            ∃ E₀ E₁ E₂ Y₀ Y₁ Y₂ : (ℕ → Ω) → ℝ,
              Bound ν₀ 128 E₀ (Real.exp (-3*A)*H) ∧ Bound ν₀ 128 E₁ (Real.exp (-3*A)*H) ∧
              Bound ν₀ 128 E₂ (Real.exp (-3*A)*H) ∧ Bound ν₀ 128 Y₀ (Real.exp (-3*A)*H) ∧
              Bound ν₀ 128 Y₁ (Real.exp (-3*A)*H) ∧ Bound ν₀ 128 Y₂ (Real.exp (-3*A)*H) ∧
              d.BriefScoreCommon hk e X uσ g a n Z (c n) D D' E₀ E₁ E₂ Y₀ Y₁ Y₂ := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num)] with β p
  filter_upwards [Gauge.exists_large (β:=β) W φ,p.sensorSetup φ W,brief_score_physical W φ p.tiny hH,
    eventually_gt_atTop (0:ℝ)] with B hg hs hp hb
  obtain ⟨l⟩ := Alarm.Direct.exists_list
  obtain ⟨i,hc,_⟩ := (Trajectory.Chart.calibrated_heat φ W p hT le_rfl hb l).exists
  let q := p.heatSeed φ W B
  let m := p.heatCandidate φ W B l i
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hδ : q.δ ≤ β := hc.gap.le
  obtain ⟨family⟩ := hc.family
  have hM := hg q m hc.step
  obtain ⟨K,u,hs⟩ : ∃ K u, SensorSetup W φ m B K u := ⟨_,_,hs l i⟩
  obtain ⟨a,G,L,C₀,hG,hL,hC,hp⟩ := hp q m hs family hh hδ
  refine ⟨q,m,K,a,focusGrowth q.setup.M G L C₀,?_,?_⟩
  · intro n
    have := q.setup.nonneg
    have := zero_le_one.trans hG
    have := zero_le_one.trans hL
    unfold focusGrowth focusMultiplier focusFactor
    positivity
  filter_upwards [hp] with R hp
  filter_upwards [hp,eventually_gt_atTop (0:ℝ)] with J hp hJ
  obtain ⟨n,he⟩ := hp
  refine ⟨n,?_⟩
  intro θ hθ hθ' M hM' Z hZ f
  refine ⟨large_exponent _ _ _,?_⟩
  intro σ hσ uσ
  obtain ⟨g₀⟩ := brief_full_rule q hσ uσ
  let g := g₀.single
  refine ⟨g,?_⟩
  have hβ : β ≤ 1/100000000 := p.tiny
  have ht₁ : θ ≤ 1 := hθ'.trans (by norm_num)
  obtain ⟨N₀,h₀'⟩ := eventually_atTop.1 ((he θ M Z hZ hσ uσ g).and ((Tangent.Radii.fits hθ ht₁).and
    ((Tangent.Radii.prepared hθ hM').and (Tangent.Radii.regime (le_refl 0) hθ hθ'))))
  filter_upwards [hM,Gauge.rooms_of_safe W φ m B (2*J) hM (by positivity),
    eventually_ge_atTop (N₀+1),eventually_ge_atTop (2:ℝ)] with A hg hr h₁ h₂
  obtain ⟨s⟩ := hg
  refine ⟨s,?_⟩
  intro x₀ hx hrun N
  have hn : N₀ ≤ N := by unfold N;linarith only [h₁,Nat.lt_floor_add_one A]
  have hw : ∀ᶠ u in 𝓝 (-A,x₀,(0:State)), s.Room u := hr s
    (by change A ≤ - -A;rw [neg_neg]) (by change - -A ≤ (⌊A⌋₊:ℝ)+1;rw [neg_neg];exact (Nat.lt_floor_add_one A).le)
    (by change Trajectory.Body.Safe β (2*J) (- -A) x₀; rwa [neg_neg])
  obtain ⟨he,hf,hgrid,hreg⟩ := h₀' N hn
  have fit := hf (Nat.floor_le (by linarith only [h₂] : 0 ≤ A))
    (by linarith only [h₂,Nat.lt_floor_add_one A])
  have hm : MeasurableSet (Set.univ : Set (ℕ → Ω)) := MeasurableSet.univ
  let d := Board.create fit hβ hw (hgrid fit) hm
  have hdg := create_good_of_monotone fit hβ hw (hgrid fit) hm
    (fun _ hi => d.level_le le_rfl hi hreg)
  have hs := hdg.trans (Set.inter_univ _)
  exact ⟨d,hs,he d hreg hx hrun hs.subset⟩


#print axioms T_earlier_score_transport


end Board
end Gauge
end Critical.Shield.Method.Vary
end