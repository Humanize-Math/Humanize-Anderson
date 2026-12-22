import PaperAlignment.PowerCrudeMeasRow
import PaperAlignment.EarlierFocusedLocal
import PaperAlignment.EarlierDriftInputs
import PaperAlignment.EarlierNearResidual

/-! Crude global row moments, and simultaneous raw input comparison near the two endpoints. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedRawUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

theorem jump_global_moments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ H →
      ∀ {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ),
      ∀ {t : ℝ} (e : s.Shot t) (u : PT),
      Bound ν₀ 256 (d.rowEntry hk X e.bound e.arc u)
        (Real.exp ((historyExponent m+56)*A)*H) := by
  filter_upwards [charged_moment W φ m B hh,Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (Room.crudeReserve q B)),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (3*crudeRowRate β))] with N h hr hl
  intro A θ M s w d ha hw X H hv k hk t e u
  have hp := s.pos
  have hf := hv.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hv)
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 13*A)))
  have hh := h d ha hw X hf
  have hu := Real.exp_le_exp.mpr d.fit.low
  have h₀' : d.AllRadii X 256 (Real.exp ((historyExponent m+52+4)*A)*H) := d.all_radii hh (by decide) (hr.trans hu) (hl.trans hu)
  rw [show historyExponent m+52+4 = historyExponent m+56 by ring] at h₀'
  exact ((h₀' hk e.bound e.arc).2 u).bound (d.rowEntry_measured_global hk X e.bound e.arc u)

def jumpInputs (d : Board s w N θ M) (e : s.Shot y) (b : UnitTorus) (U D γ : ℝ)
    (g : EarlierDrift) :=
  ∀ᵐ z ∂twins W (testing U b),
    z.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    z.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
      g.test d.room.self_of_nhds e.bound e.arc (U/2) b z.1 z.2 ∧
      d.NearInputs e 0 b (U/2) (D*Real.exp (-(γ*(U/2/Real.exp y)))) z.1 z.2

theorem jump_inputs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles)
    (hβ : β ≤ 1/100000000) :
    ∃ (L D γ : ℝ) (g : EarlierDrift), 2 ≤ L ∧ 0 < D ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {A C θ M J : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
      ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      ∀ (e : s.Shot y), Alarm.Thermal.Slender y → ∀ (b : UnitTorus) {U : ℝ},
      L*Real.exp y ≤ U → d.jumpInputs e b U D γ g := by
  obtain ⟨D₀,g,hD₀,hf⟩ := earlier_drift_inputs W φ m B hp
  obtain ⟨D₁,D,γ,hD₁,hD,hγ,hg⟩ := near_inputs W φ m B hp
  obtain ⟨A₀,hA⟩ := eventually_atTop.1 (hf.and hg)
  let L₀ := max (max (2*D₀) (2*D₁)) (8*(φ.radius+m.d.φ.radius))
  have hL₀ : 2*D₀ ≤ L₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hL₁ : 2*D₁ ≤ L₀ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨L₀,D,γ,g,by linarith only [hL₀,hD₀],hD,hγ,?_⟩
  filter_upwards [eventually_ge_atTop A₀] with N hn A C θ M J x s d hr hx k hk y hl hu e hs b U hU
  have he := (d.earlier_shot_horizon e hβ hk hl hu).2.2
  have hw := (d.earlier_board_strength hx).1
  have ht' := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht'
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht'
  have heq : Real.sqrt ((Real.exp y)^2) = Real.exp y := Real.sqrt_sq (Real.exp_pos _).le
  have h₀' := ((d.fit.site_le hr (Nat.zero_le k) hk.le).trans hl).trans_eq heq.symm
  have h₁ := d.tiny_padding hw he le_rfl h₀' ht'
  rw [heq] at h₁
  obtain ⟨hf,hg⟩ := hA A (hn.trans d.fit.low)
  have h₂ : D₀*Real.exp y ≤ U/2 := by
    linarith only [mul_le_mul_of_nonneg_right hL₀ (Real.exp_pos y).le,hU]
  have h₃ : D₁*Real.exp y ≤ U/2 := by
    linarith only [mul_le_mul_of_nonneg_right hL₁ (Real.exp_pos y).le,hU]
  have h₄ := mul_le_mul_of_nonneg_right
    (show 8*(φ.radius+m.d.φ.radius) ≤ L₀ from le_max_right _ _) (Real.exp_pos y).le
  have h₅ : 0 ≤ U := by linarith only [h₂,mul_nonneg (zero_le_one.trans hD₀) (Real.exp_pos y).le]
  filter_upwards [hf d.room.self_of_nhds he e.arc hs (x:=b) h₂ (U:=U)
    (by linarith only [h₁,h₄,hU,h₅]),hg d e he hs 0 b h₃ (U:=U)
    (by linarith only [h₁,h₄,hU])] with z hf hg hz hz'
  exact ⟨hf,hg hz hz'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary