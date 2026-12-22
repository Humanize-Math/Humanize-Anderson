import PaperAlignment.PowerMarkedWeight
import Critical.AnnulusFreeGradientTwinInsert
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance markedPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000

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

variable {v : V}


variable {c : ℝ}

open private full_fourth from Critical.AnnulusFreeGradientTwinInsert

private theorem scale_high (hr : 0 < r) (hu : ScaledEighth u x κ r Z) :
    let f := fun y => ‖weightedColumn (2*κ) r x (((r^2:ℝ):ℂ) • u) y‖^8
    Integrable f ν ∧ (∫ y, f y ∂ν) ≤ Z^4*r^4 := by
  intro f
  let g := fun y => ‖weightedColumn (2*κ) r x u y‖^8
  have he : f =ᵐ[ν] (fun y => (r^2)^8 * g y) := by
    unfold f g
    rw [show weightedColumn (2*κ) r x (((r^2:ℝ):ℂ) • u) =
      (((r^2:ℝ):ℂ) • weightedColumn (2*κ) r x u) by unfold weightedColumn;rw [map_smul]]
    filter_upwards [Lp.coeFn_smul ((r^2:ℝ):ℂ) (weightedColumn (2*κ) r x u)] with y hy
    rw [hy,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),mul_pow]
  refine ⟨(hu.1.const_mul ((r^2)^8)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hu.2 (by positivity)).trans_eq ?_
  field_simp
  <;> ring

private theorem pair_cost (hk : 0 < κ) (hr : 0 < r) (hc : 1 ≤ c)
    (hu : ScaledEighth u x κ r Z) (hv : ScaledEighth v x κ r Z)
    (hd : c^4*‖u-v‖ ≤ C) :
    let L := C^2 + 2^8*(Z^4+Z^4) + baseVolume hk + Z^4
    let a := ((r^2:ℝ):ℂ)
    Cost (weightedColumn κ r x (a • u)) (L*r^4) ∧
    Cost (weightedColumn κ r x (a • v)) (L*r^4) ∧
    Cost (weightedColumn κ r x ((c:ℂ) • (a • u-a • v))) (L*r^4) := by
  intro L a
  obtain ⟨h₁,h₂⟩ := scale_high hr hu
  obtain ⟨h₃,h₄⟩ := scale_high hr hv
  have hh : c^4*‖a • u-a • v‖ ≤ C*r^2 := by
    rw [← smul_sub,norm_smul,show ‖a‖ = r^2 by rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
    ring
  refine ⟨full_fourth hk hr h₁ h₂ (by positivity) C,
    full_fourth hk hr h₃ h₄ (by positivity) C,?_⟩
  refine (twin_fourth hk.le hr hc h₁ h₃ h₂ h₄ hh).mono ?_
  unfold L
  have hb : 0 ≤ baseVolume hk := decayVolume_nn _
  linarith only [mul_nonneg hb (by positivity : 0 ≤ r^4),
    (by positivity : 0 ≤ Z^4*r^4)]

theorem pair_insertion {u' v' : V} {y : UnitTorus}
    (hk : 0 < κ) (hr : 0 < r) (hc : 1 ≤ c)
    (hu : ScaledEighth u x κ r Z) (hv : ScaledEighth v x κ r Z)
    (hu' : ScaledEighth u' y κ r Z) (hv' : ScaledEighth v' y κ r Z)
    (hd : c^4*‖u-v‖ ≤ C) (hd' : c^4*‖u'-v'‖ ≤ C) (Q : C(UnitTorus,ℝ)) :
    c*‖⟪perturbing Q u,u'⟫_ℂ - ⟪perturbing Q v,v'⟫_ℂ‖ ≤
      Spatial.Gate.energy Q * (2*twinUnit hk C (Z^4))/r^2 := by
  let L := C^2 + 2^8*(Z^4+Z^4) + baseVolume hk + Z^4
  let a := ((r^2:ℝ):ℂ)
  have hb : 0 ≤ baseVolume hk := decayVolume_nn _
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨_,h₂,he⟩ := pair_cost hk hr hc hu hv hd
  obtain ⟨h₁,_,he'⟩ := pair_cost hk hr hc hu' hv' hd'
  have hf := weighted_insertion hk.le hr he h₁ Q
  have hg := weighted_insertion hk.le hr h₂ he' Q
  have hh : Real.sqrt (L*r^4) = twinUnit hk C (Z^4)*r^2 := by
    rw [Real.sqrt_mul hL,show r^4=(r^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
    rfl
  have hc' := zero_le_one.trans hc
  rw [hh,map_smul,inner_smul_left,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg hc'] at hf
  rw [hh,inner_smul_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc'] at hg
  rw [map_sub,inner_sub_left] at hf
  rw [inner_sub_right] at hg
  have hi := (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub
    (⟪perturbing Q (a • u),a • u'⟫_ℂ) (⟪perturbing Q (a • v),a • u'⟫_ℂ)
    (⟪perturbing Q (a • v),a • v'⟫_ℂ)) hc')
  rw [mul_add] at hi
  have hj := hi.trans (add_le_add hf hg)
  unfold a at hj
  simp only [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_sub,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hj
  have hd₀ := Real.exp_le_one_iff.mpr (show -(2*κ)*(dist x y/r) ≤ 0 from
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hs : 0 ≤ twinUnit hk C (Z^4) := Real.sqrt_nonneg _
  have hv := (mul_le_of_le_one_right (mul_nonneg (Spatial.Fourth.bill_nn κ r x Q)
    (mul_nonneg hs (sq_nonneg r))) hd₀).trans (mul_le_mul_of_nonneg_right
      (bill_energy hk.le hr x Q) (mul_nonneg hs (sq_nonneg r)))
  have h₀ := hj.trans (add_le_add hv hv)
  rw [le_div_iff₀ (sq_pos_of_pos hr)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  linarith only [h₀]

end Gauge.Room
end Critical.Shield.Method.Vary

