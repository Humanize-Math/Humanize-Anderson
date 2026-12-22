import Critical.TransitBoardJumpMassFee

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardJumpGap : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance boardJumpGapTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {n : ℕ} {C : ℝ}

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
variable {E : Set (ℕ → Ω)}

open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
variable [StandardBorelSpace Ω] [Nonempty Ω]
open Cubic (Channels readings commonGap)
open Cubic.Warm
variable {x : State} (h : s.Room (-A,x,0)) (hw : ∀ᶠ u in 𝓝 (-A,x,(0:State)), s.Room u)
local notation "τ₀" => s.grid.logPoint (j+1)




open Tangent.Even

def EndMassSwitchLaw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B b C A : ℝ) : Prop :=
  ∀ {s : Gauge W φ m B A} {x : State} {R u J σ t : ℝ} {j : ℕ}
    (h : s.Room (-A,x,0)) (X : Bloc),
    MeanPath.Interior (s.sample x) P R u → Trajectory.Body.Safe β J A x →
    s.FreeLevel x → (ν₀).real (h.safe s.grid.k)ᶜ ≤ Real.exp (-(crudePrice m+2)*A) →
    ‖x.2.1‖ ≤ 1 → 0 ≤ σ → ‖forward t x.2.1 X‖ ≤ Real.exp (7*A)*σ →
    ∀ (hj : j < s.grid.k), s.grid.logPoint (j+1) = -β*A →
    h.RawSwitch hj (forward t x.2.1 X) σ b C →
    12*A*(radiusTime (-β*A) * |Cubic.paired ν₀ (h.records t X (j+1) (-β*A)) 0 -
      Cubic.paired ν₀ (h.records t X j (-β*A)) 0|)*A ≤ σ

theorem end_mass_switch_laws
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C : ℝ)
    (hu : β ≤ 1) (hm : m.Profiles) (hb : 0 < b) (hb' : 8*b < 3*β/4) :
    ∀ᶠ A in atTop, EndMassSwitchLaw W φ m B b C A := by
  obtain ⟨D₁,hD⟩ := match_laws W φ m B C hm
  obtain ⟨δ,hδ,ht⟩ := spatial_tails q
  obtain ⟨γ,hγ,hp⟩ := marked_panel q
  obtain ⟨c,hc,hv⟩ := tangent_caps W φ m B hm
  obtain ⟨K,hK⟩ := jump_windows hb (zero_lt_one : (0:ℝ) < 1) 0 12
  filter_upwards [hD,ht,hp,hv,hK,JetCut.geometry q.beta,Board.switch_ready W φ m B,
    full_quiet W φ m B hu hb',quiet_budgets hγ hb β D₁,JetCut.tail_budgets hδ (c+7) b]
    with A hD hs he hv hw hg hr hq h₀ hf s x R u J σ t j h X hi hx fr hsafe hx' hσ hx₀ hj ht' hraw
  let v := forward t x.2.1 X
  have ha := s.pos
  have hc' : Real.exp (7*A) ≤ Real.exp ((c+7)*A) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hc]) ha.le)
  have hk : ‖Trajectory.Body.kinetic v.2.1‖ ≤ Real.exp ((c+7)*A)*σ :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans
        (hx₀.trans (mul_le_mul_of_nonneg_right hc' hσ)))))
  have hv' : ∀ l ≤ s.grid.k, Capped ν₀ 4 (fun z => h.tangentJet l z v)
      (Real.exp ((c+7)*A)*σ) := by
    intro l hl'
    refine (hv h fr.around (by change A/2 ≤ - -A;linarith only [ha]) hx' v l hl').mono ?_
    rw [add_mul,Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx₀ (Real.exp_pos _).le
  have h₂ := hg ht'.le ((hr s).2.2 h hj.le (s.grid.arc_right j)).start
  have hπ := h₂.circle
  rw [jump_clock hj] at hπ
  have hmatched := hD h hj fr.around hx' hσ hx₀ hraw
  obtain ⟨U,V,p,q₁,c₀,d₀,h₁,h₂',hgap⟩ := h.switch_gap fr.around hj (hr s)
    (he h hj (hr s) hπ) h₀ hσ (hq hi hx h hsafe hj) hmatched hs hδ h₂ hf hk hv'
  rw [← ht']
  refine le_trans ?_ (hw.fee hσ)
  apply mul_le_mul_of_nonneg_right _ ha.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (h.switch_mass_estimate fr.around hj t X).trans ?_
  rw [h.switch_adjusted fr.around hj _ c₀ d₀ h₁ h₂']
  exact hw.switch (Alarm.Mass.pos _) (by rw [jump_clock hj];exact s.grid.unit _ hj) hσ hgap

end Room
end Gauge
end Critical.Shield.Method.Vary
