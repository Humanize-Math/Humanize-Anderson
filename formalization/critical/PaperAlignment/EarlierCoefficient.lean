import PaperAlignment.EarlierSeparation

/-! Recovered kernel coefficients and the error for an arbitrary input operator. -/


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


variable {p : PT}

def PriceKernel (p : PT) (r κ M : ℝ) (K : PT → ℂ) :=
  Integrable K ν₂ ∧ ∃ D : PT → ℝ, Integrable D ν₂ ∧ (∫ z, D z ∂ν₂) ≤ M ∧
    ∀ z, ‖K z‖ ≤ D z ∧ ∀ m : ℝ, m*r ≤ dist p.1 p.2 →
      m*r/2 ≤ dist z.1 z.2 ∨ ‖K z‖ ≤ Real.exp (-(κ/6*m))*D z

theorem PriceKernel.scale {K : PT → ℂ} {c : ℝ} (h : PriceKernel p r κ M K)
    (hc : 0 ≤ c) :
    PriceKernel p r κ (c*M) (fun u => (c:ℂ)*K u) := by
  obtain ⟨hK,D,hD,hm,hz⟩ := h
  refine ⟨hK.const_mul _,fun z => c*D z,hD.const_mul _,?_,?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm hc
  intro z
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
  refine ⟨mul_le_mul_of_nonneg_left (hz z).1 hc,?_⟩
  intro m hm
  rcases (hz z).2 m hm with hh|hh
  · exact .inl hh
  exact .inr ((mul_le_mul_of_nonneg_left hh hc).trans_eq (by ring))

theorem PriceKernel.raise {K : PT → ℂ} (h : PriceKernel p r κ M K) (hm : M ≤ L) :
    PriceKernel p r κ L K := by
  obtain ⟨hK,D,hD,hm',hz⟩ := h
  exact ⟨hK,D,hD,hm'.trans hm,hz⟩

private theorem pair_norm {u v : H} {U V : ℝ} (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) (T : Op) :
    ‖⟪u,T v⟫_ℂ‖ ≤ U*(‖T‖*V) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul hu
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem ShellBill.coefficient (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    (hL : 0 < L) (hE : E ≤ 1)
    (hf : ShellBill ht p.1 r κ L (L*E) f)
    (hg : ShellBill ht p.2 r κ L (L*E) g) :
    ∃ K : PT → ℂ, PriceKernel p r κ ((legMass hk*r^2*L)^2) K ∧
      ∀ T : Op, ‖⟪f,T g⟫_ℂ - ∫ z, K z * physicalHeatSmoothedKernel ht T z ∂ν₂‖ ≤
        3*L^2*E*‖T‖ := by
  obtain ⟨u,hfu,hu'⟩ := hf
  obtain ⟨v,hgv,hv'⟩ := hg
  have ha := hfu.bound hr hu hk.le
  have hb := hgv.bound hr hu hk.le
  have hc : ‖g‖ ≤ 2*L := by
    have hh := (norm_add_le (g-v) v).trans (add_le_add hv' hb)
    rw [sub_add_cancel] at hh
    exact hh.trans (by rw [two_mul];exact add_le_add (mul_le_of_le_one_right hL.le hE) le_rfl)
  obtain ⟨a,ha',hau⟩ := hfu
  obtain ⟨b,hb',hbv⟩ := hgv
  refine ⟨coeff a b,⟨coeff_int a b,density p r κ a b,density_int _ _ _ _ _,
    density_bound hr hu hk hL ha' hb',fun z =>
      ⟨coeff_unit hr hu hk a b p z,fun _ h => coeff_gap hr hu hk a b h⟩⟩,?_⟩
  intro T
  have he := coeff_kernel ht T a b
  dsimp only at he
  rw [←hau,←hbv] at he
  rw [←he,show ⟪f,T g⟫_ℂ - ⟪u,T v⟫_ℂ = ⟪f-u,T g⟫_ℂ + ⟪u,T (g-v)⟫_ℂ by
    rw [map_sub,inner_sub_right,inner_sub_left];abel]
  exact (norm_add_le _ _).trans ((add_le_add (pair_norm hu' hc T) (pair_norm ha hv' T)).trans_eq
    (by ring))

#print axioms ShellBill.coefficient
end Gauge.Board
end Critical.Shield.Method.Vary