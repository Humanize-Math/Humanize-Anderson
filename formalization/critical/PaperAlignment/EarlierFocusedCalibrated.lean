import Critical.SpatialRestartCandidate
import Critical.TransitGateActual
import PaperAlignment.EarlierFocusedChoice

/-! At each prescribed loss exponent, calibrate the actual method and prove all-window bounds on that method. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedCalibratedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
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

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


open scoped ProbabilityTheory

theorem jump_history_fit (m : Method q.setup) (hK : 2 ≤ K₀) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/(K₀+2)) :
    6*(K₀+2) ≤ historyExponent m := by
  let L := switch_exists.choose
  let D := 10*q.setup.δ
  have hD : 0 < D := mul_pos (by norm_num) q.setup.pos
  have hD' : D ≤ 1/8 := q.setup.small
  have h₀' := switch_exists.choose_spec.2 1 0
  rw [Real.smoothTransition.one_of_one_le le_rfl,Real.smoothTransition.zero_of_nonpos le_rfl,
    sub_zero,abs_one,mul_one] at h₀'
  have hL : 1 ≤ L := h₀'
  have hL' := zero_lt_one.trans_le hL
  have hm := m.pos
  have hK' : 0 < K₀+2 := by linarith only [hK]
  have h₁ : 1 ≤ L/m.H+L/D := (show 1 ≤ L/D from (one_le_div hD).mpr (by linarith only [hD',hL])).trans
    (le_add_of_nonneg_left (by positivity))
  have h₂ : K₀+2 ≤ 17/D := by
    refine (le_div_iff₀ hD).mpr ?_
    have h₃ : q.setup.δ*(K₀+2) ≤ 1 := (le_div_iff₀ hK').mp (hδ.trans hβ)
    unfold D
    linarith only [h₃]
  have h₃ : 1 ≤ 2*m.H+1+6*D := by linarith only [hm,hD]
  have h₄ : K₀+2 ≤ gateRate m L := by
    have hg := h₂.trans (le_mul_of_one_le_right (by positivity) h₃)
    exact (hg.trans (le_mul_of_one_le_left (hK'.le.trans hg) h₁)).trans
      (le_mul_of_one_le_left (by positivity) (show 1 ≤ 2*L by linarith only [hL]))
  have h₅ : 1 ≤ q.setup.loss.K := (le_max_left _ _).trans (le_max_right _ _)
  have he : 6 ≤ q.setup.M := by linarith only [q.setup.amp]
  exact (mul_le_mul he h₄ hK'.le q.setup.nonneg).trans
    (le_mul_of_one_le_right (amplification_nonneg m) h₅)

variable [HeatRatio]
set_option maxHeartbeats 8500000

/-- At fixed input accuracy K₀ this uses the actual calibrated candidates, with
    no assumed clipping or screening estimates. The rare bound uses 64, the
    point and locality bounds and the reference charge use 128. -/
theorem T_supp_fixed_orders (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (K₀ : ℝ) (hK : 2 ≤ K₀) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧ ∀ v o : ℕ,
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ H →
            d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H ∧ d.JumpSuppression e X k v o H ∧ d.JumpSuppressionRatio e X k v o H := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  have hK' : 0 < K₀+2 := by linarith only [hK]
  have hlow : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/(K₀+2) :=
    nhdsWithin_le_nhds (ge_mem_nhds (by positivity : 0 < 1/(K₀+2)))
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num),hlow] with β p hβ
  filter_upwards [p.sensorSetup φ W,p.restart_cover φ W hT,Gauge.exists_large (β:=β) W φ,
    ready_jump_every_window W φ (historyExponent (p.base φ)) (historyExponent_nonneg _) p.tiny,
    eventually_gt_atTop (0:ℝ)] with B hs hr hg hp hb
  obtain ⟨l⟩ := Alarm.Direct.exists_list
  obtain ⟨n,⟨hc,_⟩,hr⟩ := ((Trajectory.Chart.calibrated_heat φ W p hT le_rfl hb l).and (hr l)).exists
  let q := p.heatSeed φ W B
  let m := p.heatCandidate φ W B l n
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hδ : q.δ ≤ β := hc.gap.le
  obtain ⟨family⟩ := hc.family
  have hM := hg q m hc.step
  have he := hp m (p.candidate_history φ W B l n) (hs l n) hr hc.screens family hh hδ hM K₀ hK
    (jump_history_fit m hK hδ hβ)
  refine ⟨q,m,hM,?_⟩
  filter_upwards [he,jump_trigger_estimate W φ m family hh hb hδ p.tiny,
    jump_trigger_ratio_estimate W φ m family hh hb hδ p.tiny] with R he ht hu
  filter_upwards [he,ht,hu] with J he ht hu
  intro θ hθ M
  obtain ⟨a,τ,ht',he⟩ := he hθ M
  refine ⟨a,τ,ht',?_⟩
  intro v o
  filter_upwards [he,ht (a+1+v+o),hu (a+1+v+o)] with N he ht hu
  intro A C x₀ s d hreg hx hrun hfilter k hk y h₁ h₂ e X H hX
  obtain ⟨h₃,h₄⟩ := he d hreg hx hrun hfilter hk y h₁ h₂ e X hX
  refine ⟨h₃,h₄,?_,?_⟩
  · intro l hj hj' hl₀ p V ι I S hI he
    exact (h₄ hj hj' hl₀ p).2 v o I S hI (fun i hi => ht d hreg hx hrun hk y h₁ h₂ e (he i hi))
  intro l hj hj' hl₀ p V ι I S hI he
  exact (h₄ hj hj' hl₀ p).2 v o I S hI (fun i hi => hu d hreg hx hrun hk y h₁ h₂ e (he i hi))

#print axioms T_supp_fixed_orders

end Board
end Gauge
end Critical.Shield.Method.Vary