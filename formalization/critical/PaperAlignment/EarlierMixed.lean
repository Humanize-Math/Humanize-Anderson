import PaperAlignment.EarlierNormalize

/-! One of the recovered legs may carry an additional small factor. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open scoped ContinuousMap
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


variable {L : ℝ}


variable {p : PT} {U V : ℝ}

theorem mixed_density_bound (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    (hU : 0 < U) (hV : 0 < V) (hf : ‖Decay.weight (screeningDistanceWeight p.1 r κ) f‖ ≤ U)
    (hg : ‖Decay.weight (screeningDistanceWeight p.2 r κ) g‖ ≤ V) :
    (∫ z, density p r κ f g z ∂ν₂) ≤ (legMass hk*r^2)^2*(U*V) := by
  unfold density
  rw [integral_prod_mul]
  have hh := legMass_pos hk
  exact (mul_le_mul (legDensity_bound hr hu hk hU hf) (legDensity_bound hr hu hk hV hg)
    (integral_nonneg (fun _ => by unfold legDensity; positivity)) (by positivity)).trans_eq (by ring)

private theorem mixed_pair_norm {u v : H} {U V : ℝ} (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) (T : Op) :
    ‖⟪u,T v⟫_ℂ‖ ≤ U*(‖T‖*V) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul hu
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem ShellBill.mixed (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    (hU : 0 < U) (hV : 0 < V) (hu'₀ : U ≤ L) (hv'₀ : V ≤ L) (hE : E ≤ 1)
    (hf : ShellBill ht p.1 r κ U (L*E) f)
    (hg : ShellBill ht p.2 r κ V (L*E) g) :
    ∃ K : PT → ℂ, PriceKernel p r κ ((legMass hk*r^2)^2*(U*V)) K ∧
      ∀ T : Op, ‖⟪f,T g⟫_ℂ - ∫ z, K z * physicalHeatSmoothedKernel ht T z ∂ν₂‖ ≤
        3*L^2*E*‖T‖ := by
  obtain ⟨u,hfu,hu'⟩ := hf
  obtain ⟨v,hgv,hv'⟩ := hg
  have hL := hU.trans_le hu'₀
  have ha := (hfu.bound hr hu hk.le).trans hu'₀
  have hb := (hgv.bound hr hu hk.le).trans hv'₀
  have hc : ‖g‖ ≤ 2*L := by
    have hh := (norm_add_le (g-v) v).trans (add_le_add hv' hb)
    rw [sub_add_cancel] at hh
    exact hh.trans (by rw [two_mul];exact add_le_add (mul_le_of_le_one_right hL.le hE) le_rfl)
  obtain ⟨a,ha',hau⟩ := hfu
  obtain ⟨b,hb',hbv⟩ := hgv
  refine ⟨coeff a b,⟨coeff_int a b,density p r κ a b,density_int _ _ _ _ _,
    mixed_density_bound hr hu hk hU hV ha' hb',fun z =>
      ⟨coeff_unit hr hu hk a b p z,fun _ h => coeff_gap hr hu hk a b h⟩⟩,?_⟩
  intro T
  have he := coeff_kernel ht T a b
  dsimp only at he
  rw [←hau,←hbv] at he
  rw [←he,show ⟪f,T g⟫_ℂ - ⟪u,T v⟫_ℂ = ⟪f-u,T g⟫_ℂ + ⟪u,T (g-v)⟫_ℂ by
    rw [map_sub,inner_sub_right,inner_sub_left];abel]
  exact (norm_add_le _ _).trans ((add_le_add (mixed_pair_norm hu' hc T) (mixed_pair_norm ha hv' T)).trans_eq
    (by ring))

end Gauge.Board
end Critical.Shield.Method.Vary