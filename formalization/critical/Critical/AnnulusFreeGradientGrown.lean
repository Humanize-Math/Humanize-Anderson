import Critical.AnnulusFreeGradientScaled
import Critical.SpatialRestartGreenWeight
import Critical.TransitHeatPulse
import Critical.TangentStartTape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance physicalColumnsGrownFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}


open Shot.Backheat

theorem weightedColumn_reverse (hr : 0 < r) (hu : r ≤ 1) (hb : 0 ≤ b)
    (hk : 3*κ ≤ 2*b/3) (x : UnitTorus) (u : V) :
    ‖weightedColumn κ r x u‖ ≤ ‖Decay.weight (screeningDistanceWeight x r b) u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [torusMultiplication_coe (Spatial.Fourth.radial κ r x) u,
    torusMultiplication_coe (unitTorusExponentialWeight (screeningDistanceWeight x r b)) u]
    with y hy he
  rw [weightedColumn,hy,Decay.weight,he,norm_mul,norm_mul]
  change ‖(Real.exp (3*κ*(dist y x/r)):ℂ)‖ * ‖u y‖ ≤
    ‖(Real.exp (screeningDistanceWeight x r b y):ℂ)‖ * ‖u y‖
  simp only [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have he' := (screeningDistanceWeight_bounds x y hr hu hb).1
  refine (mul_le_mul_of_nonneg_right hk (div_nonneg dist_nonneg hr.le)).trans
    (le_trans ?_ he')
  exact le_of_eq (by ring)

theorem weightedColumn_green {Y : Type} [MeasurableSpace Y]
    {a : Contact Y β} {z : Y} (hβ : 0 < β) (hr : 0 < r) (hu : r ≤ 1)
    (hb : 0 ≤ b) (hk : 3*κ ≤ 2*b/3) (hg : a.WeightedGreen r b z)
    (x : UnitTorus) (u : V) :
    ‖weightedColumn κ r x (a.G z u)‖ ≤
      (2/β*r^2)*‖Decay.weight (screeningDistanceWeight x r b) u‖ := by
  refine (weightedColumn_reverse hr hu hb hk _ _).trans ?_
  have he := Board.Green.inverse_growth (ψ:=Decay.radial x r b)
    (by positivity : 0 ≤ 2/β*r^2) (a.a.sym_screen a.s a.b a.G a.inverse z)
    (hg x) u
  simpa only [Decay.radial,neg_neg] using he

theorem weightedColumn_source (hβ : 0 < β) (hr : 0 < r) (hu : r ≤ 1)
    (hb : 0 ≤ b) (hk : 3*κ ≤ 2*b/3) (hg : a.WeightedGreen r b z)
    (hS : a.S = r^2) (hw : PulseWeight b C)
    (hτ : a.S/32 ≤ t) (hτ' : t ≤ a.S/16) (x : UnitTorus) :
    ‖weightedColumn κ r x (column a z ht x)‖ ≤ 2/β*C := by
  have ha := a.positive
  have hs : a.S ≤ 1 := hS.le.trans (pow_le_one₀ hr.le hu)
  have he := hw ha hs ht hτ hτ' x
  rw [show Real.sqrt a.S = r by rw [hS,Real.sqrt_sq hr.le],
    map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le,hS] at he
  refine (weightedColumn_green hβ hr hu hb hk hg x (physicalHeatVector ht x)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

open RealAxis.HeatSymbol

theorem radial_columns (Ω : Type) [MeasurableSpace Ω] (q : Plan β) :
    ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧
    ∀ {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Real.exp t ≤ 1 → 2*Real.pi*Real.exp t ≤ 1 →
      let a := h.contact hl ht
      ∀ {τ : ℝ} (hτ : 0 < τ), a.S/32 ≤ τ → τ ≤ a.S/16 →
        ∀ {κ : ℝ}, κ ≤ b → ∀ z x,
          ‖weightedColumn κ (Real.exp t) x (column a z hτ x)‖ ≤ C := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨b,hb,_,_,h⟩ := Contact.weighted_green (Ω:=ℕ → Ω) q.beta hc zero_lt_one
  obtain ⟨C,hC,hw⟩ := pulse_weight hb.le
  have hp := q.beta
  refine ⟨b/8,2/β*C,by positivity,by positivity,?_⟩
  intro P W φ B A m s w h₀ l hl t ht hu hπ a τ hτ h₁ h₂ κ hk z x
  have hr := Real.exp_pos t
  have hy : a.S = (Real.exp t)^2 := by change time (-t) = _;rw [time,neg_neg]
  have hg := h hr hu hπ h₀.cube a z rfl hy (h₀.prior_prepared hl ht hr hy z)
  exact weightedColumn_source hp hr hu hb.le (by linarith only [hk,hb]) hg hy hw h₁ h₂ x

end Gauge.Room
end Critical.Shield.Method.Vary
