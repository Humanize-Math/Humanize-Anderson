import PaperAlignment.EarlierUniRatePhysical
import PaperAlignment.EarlierUniFarCommon
import PaperAlignment.EarlierBriefCoupledConstruct
import PaperAlignment.PowerLensMildInputs

/-! All geometric and heat-column comparison inputs on the same pair of samples agreeing in the testing ball. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniRawUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel

open Alarm.OffBall Alarm.Selection
variable {κ G Y m₀ D δ ξ F c Z γ S U J₀ : ℝ} {w₀ z z' : ℕ → Ω} {H : Finset ℕ}
variable {b : UnitTorus} {d} {e}
local notation "jt" => s.grid.t (j+1)

variable {ω T E α C' : ℝ} {O' : EP}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
local notation "t₀" => s.grid.t (j+1)

variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {g : EarlierDrift}
variable {δ₀ C₀ K' : ℝ} {Y₁ Y₂ : EP → ℝ}

variable {b₀ : EarlierDrift} {B₀ : ℝ} {K₀ K₁ K₂ K₃ : PT → ℂ}

variable {D₀ D₁ D₂ D₃ D₄ J₁ C₁ γ₀ χ : ℝ} {E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ : (ℕ → Ω) → ℝ}
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "ξ₀" => Room.focusedExponent m

def UniRaw (d : Board s w N θ M) (e : s.Shot y) (hσ : 0 < σ) (b₀ g : EarlierDrift)
    (D₀ J₁ K' C₁ C' D δ γ γ₀ : ℝ) :=
  ∀ (x : UnitTorus) {U : ℝ}, D₀*Real.exp y ≤ U →
    ∀ᵐ z ∂twins W (testing U x),
      d.room.self_of_nhds.EarlierFocusedWindow (obs) x z.1 z.2 U K' C₁ δ
        (C'*Real.exp (-(γ*(U/Real.exp y)))) ∧
      d.room.self_of_nhds.EarlierReturnGates (obs) x z.1 z.2 U J₁ g.L g.κ g.γ
        (Real.exp (-(g.α*(U/2/Real.exp y)))) ∧
      b₀.briefTest hσ d.room.self_of_nhds e.bound e.arc (U/2) x z.1 z.2 ∧
      (z.1 ∈ d.room.self_of_nhds.safe (obs) → z.2 ∈ d.room.self_of_nhds.safe (obs) →
        d.MildNearInputs e hσ 0 x (U/2) (D*Real.exp (-(γ₀*(U/2/Real.exp y)))) z.1 z.2)

theorem uni_raw (hσ : 0 < σ) (uσ : σ ≤ 1/100)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (hβ : β ≤ 1/100000000) :
    ∃ (b₀ g : EarlierDrift) (D₀ J₁ K' C₁ C' D δ γ γ₀ : ℝ),
      1 ≤ D₀ ∧ 0 < J₁ ∧ 0 < D ∧ 0 < δ ∧ 0 < γ ∧ 0 < γ₀ ∧
      ∀ᶠ A in atTop, ∀ {N θ M C J y : ℝ} {x₀ : State} {s : Gauge W φ m B A}
        (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
        ∀ {k : ℕ}, k < Tangent.Radii.count N A θ →
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        ∀ e : s.Shot y, Alarm.Thermal.Slender y → d.UniRaw e hσ b₀ g D₀ J₁ K' C₁ C' D δ γ γ₀ := by
  obtain ⟨D₁,K',C₁,δ,C',γ,hD₁,_,_,hδ,_,hγ,hw⟩ := Room.earlier_focused_columns W φ m B family
  obtain ⟨D₂,J₁,L,κ,η,α,hD₂,hJ,hL,hκ,hη,hα,hr⟩ := Room.earlier_focused_physical W φ m B family
  let g : EarlierDrift := ⟨L,κ,η,α,hL,hκ,hη,hα⟩
  obtain ⟨D₃,b₀,hD₃,hx⟩ := Room.brief_drift_inputs hσ uσ W φ m B family.profiles
  obtain ⟨D₄,D,γ₀,hD₄,hD,hγ₀,hy⟩ := mild_near_inputs hσ uσ W φ m B family.profiles
  let D₀ := max (max D₁ D₂) (max (max (2*D₃) (2*D₄)) (8*(φ.radius+m.d.φ.radius)))
  have hb : D₁ ≤ D₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hc : D₂ ≤ D₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hd : 2*D₃ ≤ D₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have he : 2*D₄ ≤ D₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hpad : 8*(φ.radius+m.d.φ.radius) ≤ D₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨b₀,g,D₀,J₁,K',C₁,C',D,δ,γ,γ₀,hD₁.trans hb,hJ,hD,hδ,hγ,hγ₀,?_⟩
  filter_upwards [hw,hr,hx,hy] with A hw hr hx hy N θ M C J y x₀ s d h hs k hk hl hu e ht x U hU
  have hh := (d.earlier_shot_horizon e hβ hk hl hu).2.2
  have hp := (d.earlier_board_strength hs).1
  have ht₀ := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht₀
  have heq : Real.sqrt ((Real.exp y)^2) = Real.exp y := Real.sqrt_sq (Real.exp_pos _).le
  have h₀₁ := ((d.fit.site_le h (Nat.zero_le k) hk.le).trans hl).trans_eq heq.symm
  have h₁ := d.tiny_padding hp hh le_rfl h₀₁ ht₀
  rw [heq] at h₁
  have hR := Real.exp_pos y
  have h₂ : D₁*Real.exp y ≤ U := (mul_le_mul_of_nonneg_right hb hR.le).trans hU
  have h₃ : 3*(U/4) + m.padding φ d.room.self_of_nhds.data.i s.grid (s.grid.firstFace y) ≤ U := by
    linarith only [h₁,hU,mul_le_mul_of_nonneg_right hpad hR.le]
  have h₄ : D₂*Real.exp y ≤ U := (mul_le_mul_of_nonneg_right hc hR.le).trans hU
  have h₅ : D₃*Real.exp y ≤ U/2 := by linarith only [hU,mul_le_mul_of_nonneg_right hd hR.le]
  have h₆ : D₄*Real.exp y ≤ U/2 := by linarith only [hU,mul_le_mul_of_nonneg_right he hR.le]
  have hU₀ := (mul_nonneg (zero_le_one.trans hD₁) hR.le).trans h₂
  exact (hw d.room.self_of_nhds hh (x:=x) hR ((Real.sqrt_le_sqrt ht₀).trans_eq heq) h₂ h₃).and
    ((hr d.room.self_of_nhds hh e.arc (x:=x) h₄ h₃).and
      ((hx d.room.self_of_nhds hh e.arc ht (x:=x) (U:=U) h₅ (by linarith only [h₃,hU₀])).and
        (hy d e hh ht 0 x (U:=U) h₆ (by linarith only [h₃]))))


end Board
end Gauge
end Critical.Shield.Method.Vary
end