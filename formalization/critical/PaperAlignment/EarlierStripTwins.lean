import PaperAlignment.EarlierStripScale
import PaperAlignment.EarlierNormalize

/-! Deterministic envelope for a pair of legs with distinct decay factors. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripDriftUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local instance earlierStripDriftVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

variable {L w b δ σ : ℝ} {p : PT}
theorem strip_drift_kernel (hL : 0 ≤ L) (hM : 0 ≤ M) (hκ : 0 < κ) (hw : 0 < w) (hr : w ≤ r) (hu : r ≤ 1)
    (ht : 0 < t) (hl : w^2/32 ≤ t) (hh : t ≤ w^2/16)
    (hf : ‖Decay.weight (screeningDistanceWeight p.1 r κ) f‖ ≤ L)
    (hg : ‖Decay.weight (screeningDistanceWeight p.2 r κ) g‖ ≤ M) :
    let S := torusFourierHeat (L:=1) t ht.le
    ∃ K : PT → ℂ, StripKernel p r κ ((stripPulse hκ/w^2)^2*(L*M)) K ∧ K =ᵐ[ν₂] coeff (S f) (S g) := by
  intro S
  let V := coeff (S f) (S g)
  let Y := stripEnvelope p r (2*κ) ((stripPulse hκ/w^2)^2*(L*M))
  have he : ∀ᵐ u ∂ν₂, ‖V u‖ ≤ Y u := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (strip_leg_decay hκ hw hr hu ht hl hh hf),Measure.quasiMeasurePreserving_snd.ae
      (strip_leg_decay hκ hw hr hu ht hl hh hg)] with u h₁ h₂
    unfold V coeff
    rw [norm_mul,norm_star]
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq ?_
    have he : Real.exp (taperLeg p.1 r κ u.1) * Real.exp (taperLeg p.2 r κ u.2) =
        Real.exp (-(2*κ/3 * ((dist u.1 p.1 + dist u.2 p.2)/r))) := by
      unfold taperLeg
      simp only [ContinuousMap.coe_mk,←Real.exp_add]
      congr 1
      ring
    unfold Y stripEnvelope
    rw [←he]
    ring
  let K := fun u => if ‖V u‖ ≤ Y u then V u else 0
  have hK : K =ᵐ[ν₂] V := he.mono (fun _ hz => if_pos hz)
  refine ⟨K,⟨(coeff_int _ _).congr hK.symm,?_⟩,hK⟩
  intro u
  unfold K
  split_ifs with h
  · exact h
  rw [norm_zero]
  unfold stripEnvelope
  positivity

private theorem strip_drift_inner {u v : H} {U V : ℝ} (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) (T : Op) :
    ‖⟪u,T v⟫_ℂ‖ ≤ U*(‖T‖*V) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul hu
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem ShellBill.strip_drift (hb : 0 < b) (hbr : b ≤ r^2)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/32)
    {U V : ℝ} (hL : 0 < L) (hU : 0 ≤ U) (hV : 0 ≤ V) (hu₁ : U ≤ 1) (hv₁ : V ≤ 1) (hE : E ≤ 1)
    (hf : ShellBill (Shot.warm_pos hb) p.1 r κ (L*U) (L*E) f)
    (hg : ShellBill (Shot.warm_pos hb) p.2 r κ (L*V) (L*E) g) :
    ∃ K : PT → ℂ, StripKernel p r κ ((stripPulse hk/b*L)^2*(U*V)) K ∧
      ∀ T : Op, ‖⟪f,T g⟫_ℂ - ∫ z, K z * physicalHeatSmoothedKernel (mul_pos hδ hb) T z ∂ν₂‖ ≤
        3*L^2*E*‖T‖ := by
  obtain ⟨u,hfu,hu'⟩ := hf
  obtain ⟨v,hgv,hv'⟩ := hg
  have ha := (hfu.bound hr hu hk.le).trans (mul_le_of_le_one_right hL.le hu₁)
  have hb₀ := (hgv.bound hr hu hk.le).trans (mul_le_of_le_one_right hL.le hv₁)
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
  obtain ⟨K,hK,heq⟩ := strip_drift_kernel (p:=p) (mul_nonneg hL.le hU) (mul_nonneg hL.le hV) hk hw (Real.sqrt_le_iff.mpr ⟨hr.le,hbr⟩)
    hu ht h₂ h₁ ha' hb'
  rw [hwb,show (stripPulse hk/b)^2*((L*U)*(L*V)) = (stripPulse hk/b*L)^2*(U*V) by ring] at hK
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
  exact (norm_add_le _ _).trans ((add_le_add (strip_drift_inner hu' hc T) (strip_drift_inner ha hv' T)).trans_eq
    (by ring))



end Gauge.Board
end Critical.Shield.Method.Vary
end

/-! Scale the deterministic envelope of a coefficient difference and keep the input tensor free. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripDriftPairUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local instance earlierStripDriftPairVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

variable {L w b δ σ : ℝ} {p : PT}

theorem strip_scaled_drift {n : ℕ} {a u A γ U V : ℝ}
    (hA : 0 < A) (hr : 0 < r) (ha : a = r^2) (hb : 0 < b) (hu : 0 ≤ u)
    (hp : u ≤ b^2) (hh : a/b ≤ A^n) (hbr : b ≤ r^2)
    (hr₁ : r ≤ 1) (hk : 0 < κ) (hδ : 0 < δ) (hδ' : δ ≤ 1/32)
    (hL : 0 < L) (hU : 0 ≤ U) (hV : 0 ≤ V) (hu₁ : U ≤ 1) (hv₁ : V ≤ 1) (hγ : 0 < γ)
    (hf : ShellBill (Shot.warm_pos hb) p.1 r κ (L*A^3/b^2*U)
      (L*A^3/b^2*Real.exp (-(γ*A^2))) f)
    (hg : ShellBill (Shot.warm_pos hb) p.2 r κ (L*A^3/b^2*V)
      (L*A^3/b^2*Real.exp (-(γ*A^2))) g) :
    ∃ K : PT → ℂ, StripKernel p r κ (((stripPulse hk*L)^2 * A^(n*7+6))/r^8*(U*V)) K ∧
      ∀ T : Op, ‖((a^3*u:ℝ):ℂ)*⟪f,T g⟫_ℂ -
        ∫ z, K z * Reading.shortReport hb hδ T z ∂ν₂‖ ≤
        pulseLoss a b (L*A^2) A γ*(b*‖T‖) := by
  have ha₀ : 0 < a := (pow_pos hr _).trans_eq ha.symm
  have he : Real.exp (-(γ*A^2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  obtain ⟨K,hK,hh'⟩ := ShellBill.strip_drift (p:=p) hb hbr hr hr₁ hk hδ hδ'
    (by positivity : 0 < L*A^3/b^2) hU hV hu₁ hv₁ he hf hg
  obtain ⟨W,hW,hw⟩ := strip_normalize hb (show 0 ≤ a^3*u by positivity) hδ hK hh'
  rw [← mul_assoc _ _ (U*V)] at hW
  exact ⟨W,hW.raise (mul_le_mul_of_nonneg_right (strip_scaled hA.le hr ha hb hp hh) (by positivity)),
    fun T => (hw T).trans (coeff_loss ha₀ hb hp (norm_nonneg _))⟩



end Gauge.Board
end Critical.Shield.Method.Vary
end

/-! Only the two change coefficients have to decay. The third term acts on the input tensor difference. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripDriftDualUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local instance earlierStripDriftDualVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

variable {L w b δ σ : ℝ} {p : PT}

private theorem strip_drift_sum {f₁ f₂ g₁ g₂ : H} {c : ℂ} {T T' : Op}
    {X Y Z : ℂ} {a b : ℝ}
    (hX : ‖c*⟪f₁-f₂,T g₁⟫_ℂ-X‖ ≤ a) (hY : ‖c*⟪f₂,T (g₁-g₂)⟫_ℂ-Y‖ ≤ a)
    (hZ : ‖c*⟪f₂,(T-T') g₂⟫_ℂ-Z‖ ≤ b) :
    ‖c*⟪f₁,T g₁⟫_ℂ-c*⟪f₂,T' g₂⟫_ℂ-(X+Y+Z)‖ ≤ 2*a+b := by
  let x := c*⟪f₁-f₂,T g₁⟫_ℂ-X
  let y := c*⟪f₂,T (g₁-g₂)⟫_ℂ-Y
  let z := c*⟪f₂,(T-T') g₂⟫_ℂ-Z
  rw [show c*⟪f₁,T g₁⟫_ℂ-c*⟪f₂,T' g₂⟫_ℂ-(X+Y+Z) = x+y+z by
    unfold x y z
    rw [inner_sub_left,map_sub,inner_sub_right,ContinuousLinearMap.sub_apply,inner_sub_right]
    ring,two_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hX hY)) hZ)

theorem strip_scaled_dual {n : ℕ} {a u A γ U : ℝ} {f' g' : H}
    (hA : 0 < A) (hr : 0 < r) (ha : a = r^2) (hb : 0 < b) (hu : 0 ≤ u)
    (hp : u ≤ b^2) (hh : a/b ≤ A^n) (hbr : b ≤ r^2)
    (hr₁ : r ≤ 1) (hk : 0 < κ) (hδ : 0 < δ) (hδ' : δ ≤ 1/32)
    (hL : 0 < L) (hU : 0 ≤ U) (hu₁ : U ≤ 1) (hγ : 0 < γ)
    (hf' : ShellBill (Shot.warm_pos hb) p.1 r κ (L*A^3/b^2)
      (L*A^3/b^2*Real.exp (-(γ*A^2))) f')
    (hg : ShellBill (Shot.warm_pos hb) p.2 r κ (L*A^3/b^2)
      (L*A^3/b^2*Real.exp (-(γ*A^2))) g)
    (hg' : ShellBill (Shot.warm_pos hb) p.2 r κ (L*A^3/b^2)
      (L*A^3/b^2*Real.exp (-(γ*A^2))) g')
    (h₁ : ShellBill (Shot.warm_pos hb) p.1 r κ (L*A^3/b^2*U)
      (L*A^3/b^2*Real.exp (-(γ*A^2))) (f-f'))
    (h₂ : ShellBill (Shot.warm_pos hb) p.2 r κ (L*A^3/b^2*U)
      (L*A^3/b^2*Real.exp (-(γ*A^2))) (g-g')) :
    let D := ((stripPulse hk*L)^2 * A^(n*7+6))/r^8
    let W := fun (K : PT → ℂ) (T : Op) => ∫ z, K z * Reading.shortReport hb hδ T z ∂ν₂
    let c := ((a^3*u:ℝ):ℂ)
    let e := fun (T : Op) => pulseLoss a b (L*A^2) A γ*(b*‖T‖)
    ∃ K₁ K₂ K₃ : PT → ℂ,
      StripKernel p r κ (D*U) K₁ ∧ StripKernel p r κ (D*U) K₂ ∧ StripKernel p r κ D K₃ ∧
      ∀ T T' : Op, ‖c*⟪f,T g⟫_ℂ-c*⟪f',T' g'⟫_ℂ-(W K₁ T+W K₂ T+W K₃ (T-T'))‖ ≤
        2*e T+e (T-T') := by
  intro D W c e
  obtain ⟨K₁,hK₁,h₁'⟩ := strip_scaled_drift (p:=p) (f:=f-f') (g:=g) hA hr ha hb hu hp hh hbr hr₁ hk hδ hδ'
    hL hU zero_le_one hu₁ le_rfl hγ h₁ (by rw [mul_one]; exact hg)
  obtain ⟨K₂,hK₂,h₂'⟩ := strip_scaled_drift (p:=p) (f:=f') (g:=g-g') hA hr ha hb hu hp hh hbr hr₁ hk hδ hδ'
    hL zero_le_one hU le_rfl hu₁ hγ (by rw [mul_one]; exact hf') h₂
  obtain ⟨K₃,hK₃,h₃'⟩ := strip_scaled_drift (p:=p) (f:=f') (g:=g') hA hr ha hb hu hp hh hbr hr₁ hk hδ hδ'
    hL zero_le_one zero_le_one le_rfl le_rfl hγ
      (by rw [mul_one]; exact hf') (by rw [mul_one]; exact hg')
  rw [mul_one] at hK₁
  rw [one_mul] at hK₂
  rw [one_mul,mul_one] at hK₃
  exact ⟨K₁,K₂,K₃,hK₁,hK₂,hK₃,fun T T' =>
    strip_drift_sum (T':=T') (h₁' T) (h₂' T) (h₃' (T-T'))⟩



end Gauge.Board
end Critical.Shield.Method.Vary
end
