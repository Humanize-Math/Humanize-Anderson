import PaperAlignment.EarlierStripKernel
import PaperAlignment.PowerLensPair

/-! Rebuild a literal boundary coefficient against the short heat reading, without using any smoothness assumption on the unknown boundary tangent. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripPairUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4200000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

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


local instance earlierStripPairVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

variable {L w b δ σ : ℝ} {p : PT}

private theorem strip_pair_norm {u v : H} {U V : ℝ} (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) (T : Op) :
    ‖⟪u,T v⟫_ℂ‖ ≤ U*(‖T‖*V) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul hu
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem ShellBill.strip_pair (hb : 0 < b) (hbr : b ≤ r^2)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/32)
    (hL : 0 < L) (hE : E ≤ 1)
    (hf : ShellBill (Shot.warm_pos hb) p.1 r κ L (L*E) f)
    (hg : ShellBill (Shot.warm_pos hb) p.2 r κ L (L*E) g) :
    ∃ K : PT → ℂ, StripKernel p r κ ((stripPulse hk/b*L)^2) K ∧
      ∀ T : Op, ‖⟪f,T g⟫_ℂ - ∫ z, K z * physicalHeatSmoothedKernel (mul_pos hδ hb) T z ∂ν₂‖ ≤
        3*L^2*E*‖T‖ := by
  obtain ⟨u,hfu,hu'⟩ := hf
  obtain ⟨v,hgv,hv'⟩ := hg
  have ha := hfu.bound hr hu hk.le
  have hb₀ := hgv.bound hr hu hk.le
  have hc : ‖g‖ ≤ 2*L := by
    have hh := (norm_add_le (g-v) v).trans (add_le_add hv' hb₀)
    rw [sub_add_cancel] at hh
    exact hh.trans (by rw [two_mul];exact add_le_add (mul_le_of_le_one_right hL.le hE) le_rfl)
  obtain ⟨a,ha',hau⟩ := hfu
  obtain ⟨b',hb',hbv⟩ := hgv
  let t := b/16-δ*b
  have hw := Real.sqrt_pos.mpr hb
  have hwb := Real.sq_sqrt hb.le
  have h₁ : t ≤ (Real.sqrt b)^2/16 := by
    rw [hwb]; exact sub_le_self _ (mul_pos hδ hb).le
  have h₂ : (Real.sqrt b)^2/32 ≤ t := by
    rw [hwb];unfold t;linarith only [mul_le_mul_of_nonneg_right hδ' hb.le]
  have ht := lt_of_lt_of_le (by positivity : 0 < (Real.sqrt b)^2/32) h₂
  let S := torusFourierHeat (L:=1) t ht.le
  obtain ⟨K,hK,heq⟩ := strip_coeff_kernel (p:=p) hk hw (Real.sqrt_le_iff.mpr ⟨hr.le,hbr⟩)
    hu ht h₂ h₁ ha' hb'
  rw [hwb] at hK
  refine ⟨K,hK,?_⟩
  intro T
  have hsplit (c : H) :
      torusFourierHeat (δ*b) (mul_pos hδ hb).le (S c) =
        torusFourierHeat (b/16) (Shot.warm_pos hb).le c := by
    unfold S
    rw [torusFourierHeat_unit_add_apply]
    have he : δ*b+t = b/16 := by unfold t;ring
    have hu' : torusFourierHeat (L:=1) _ (add_nonneg (mul_pos hδ hb).le ht.le) =
        torusFourierHeat (L:=1) (b/16) (Shot.warm_pos hb).le := by congr 1
    rw [hu']
  have he := coeff_kernel (mul_pos hδ hb) T (S a) (S b')
  dsimp only at he
  rw [hsplit,hsplit,←hau,←hbv] at he
  have he' : (∫ z, K z * physicalHeatSmoothedKernel (mul_pos hδ hb) T z ∂ν₂) =
      ⟪u,T v⟫_ℂ := by
    refine Eq.trans (integral_congr_ae ?_) he.symm
    exact heq.mono fun z hz => congrArg (· * physicalHeatSmoothedKernel (mul_pos hδ hb) T z) hz
  rw [he',show ⟪f,T g⟫_ℂ - ⟪u,T v⟫_ℂ = ⟪f-u,T g⟫_ℂ + ⟪u,T (g-v)⟫_ℂ by
    rw [map_sub,inner_sub_right,inner_sub_left];abel]
  exact (norm_add_le _ _).trans ((add_le_add (strip_pair_norm hu' hc T) (strip_pair_norm ha hv' T)).trans_eq
    (by ring))

theorem strip_normalize {u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (hδ : 0 < δ) {K : PT → ℂ}
    (hK : StripKernel p r κ M K)
    (h : ∀ T : Op, ‖⟪f,T g⟫_ℂ - ∫ z, K z * physicalHeatSmoothedKernel (mul_pos hδ hb) T z ∂ν₂‖ ≤
      E*‖T‖) :
    ∃ V : PT → ℂ, StripKernel p r κ (u/b^3*M) V ∧
      ∀ T : Op, ‖(u:ℂ)*⟪f,T g⟫_ℂ - ∫ z, V z * Reading.shortReport hb hδ T z ∂ν₂‖ ≤
        u*(E*‖T‖) := by
  refine ⟨_,hK.scale (div_nonneg hu (pow_nonneg hb.le _)),?_⟩
  intro T
  have he (z : PT) :
      ((u/b^3:ℝ):ℂ)*K z * Reading.shortReport hb hδ T z =
        (u:ℂ)*(K z*physicalHeatSmoothedKernel (mul_pos hδ hb) T z) := by
    unfold Reading.shortReport
    rw [Complex.ofReal_div,Complex.ofReal_pow]
    have hn : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    field_simp
    ring
  simp_rw [he]
  rw [integral_const_mul,←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
  exact mul_le_mul_of_nonneg_left (h T) hu

end Gauge.Board
end Critical.Shield.Method.Vary
end
