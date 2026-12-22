import Critical.AnnulusFreeGradientTwinFourth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientTwinInsertFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {v : V}


variable {c : ℝ}


def twinUnit (hk : 0 < κ) (C T : ℝ) :=
  Real.sqrt (C^2+2^8*(T+T)+baseVolume hk+T)

private theorem full_fourth (hk : 0 < κ) (hr : 0 < r)
    (hi : Integrable (fun y => ‖weightedColumn (2*κ) r x u y‖^8) ν)
    (hb : (∫ y, ‖weightedColumn (2*κ) r x u y‖^8 ∂ν) ≤ T*r^4) (hT : 0 ≤ T)
    (C : ℝ) :
    Cost (weightedColumn κ r x u) ((C^2+2^8*(T+T)+baseVolume hk+T)*r^4) := by
  have hv : activeVolume Set.univ κ r x ≤ baseVolume hk * r^4 := by
    unfold activeVolume baseVolume
    rw [setIntegral_univ]
    simpa only [dist_comm x] using
      decayVolume_bound (mul_pos (by norm_num : (0:ℝ) < 24) hk) hr x
  obtain ⟨v,hv',hv''⟩ := ActiveCost.of_eighth MeasurableSet.univ hi hb hv
  have e : v = u := Lp.ext (hv'.mono fun _ hz => hz trivial)
  subst v
  have hv₀ : 0 ≤ baseVolume hk := decayVolume_nn _
  refine hv''.mono ?_
  have h₁ := Real.sq_sqrt (mul_nonneg hv₀ (by positivity : 0 ≤ r^4))
  have h₂ := Real.sq_sqrt (mul_nonneg hT (by positivity : 0 ≤ r^4))
  nlinarith only [h₁,h₂,sq_nonneg (Real.sqrt (baseVolume hk*r^4)-Real.sqrt (T*r^4)),
    mul_nonneg (sq_nonneg C) (by positivity : 0 ≤ r^4),
    mul_nonneg hT (by positivity : 0 ≤ r^4),
    mul_nonneg hv₀ (by positivity : 0 ≤ r^4)]

theorem twin_insertion (hk : 0 < κ) (hr : 0 < r) (hc : 1 ≤ c) (hT : 0 ≤ T)
    (hu : Integrable (fun y => ‖weightedColumn (2*κ) r x u y‖^8) ν)
    (hv : Integrable (fun y => ‖weightedColumn (2*κ) r x v y‖^8) ν)
    (hu' : (∫ y, ‖weightedColumn (2*κ) r x u y‖^8 ∂ν) ≤ T*r^4)
    (hv' : (∫ y, ‖weightedColumn (2*κ) r x v y‖^8 ∂ν) ≤ T*r^4)
    (hd : c^4*‖u-v‖ ≤ C*r^2) (Q : C(UnitTorus,ℝ)) :
    c*‖⟪perturbing Q u,u⟫_ℂ - ⟪perturbing Q v,v⟫_ℂ‖ ≤
      weightedEnergy κ r x Q * (2*twinUnit hk C T)*r^2 := by
  let L := C^2+2^8*(T+T)+baseVolume hk+T
  have hb : 0 ≤ baseVolume hk := decayVolume_nn _
  have hL : 0 ≤ L := by unfold L; positivity
  have he : Cost (weightedColumn κ r x ((c:ℂ) • (u-v))) (L*r^4) := by
    refine (twin_fourth hk.le hr hc hu hv hu' hv' hd).mono ?_
    unfold L
    linarith only [mul_nonneg hb (by positivity : 0 ≤ r^4),
      mul_nonneg hT (by positivity : 0 ≤ r^4)]
  have h₁ := weighted_insertion hk.le hr he (full_fourth hk hr hu hu' hT C) Q
  have h₂ := weighted_insertion hk.le hr (full_fourth hk hr hv hv' hT C) he Q
  have hh : Real.sqrt (L*r^4) = twinUnit hk C T*r^2 := by
    rw [Real.sqrt_mul hL,show r^4=(r^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
    rfl
  have hc' := zero_le_one.trans hc
  rw [dist_self,zero_div,mul_zero,Real.exp_zero,mul_one,hh,
    map_smul,inner_smul_left,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg hc'] at h₁
  rw [dist_self,zero_div,mul_zero,Real.exp_zero,mul_one,hh,
    inner_smul_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc'] at h₂
  rw [map_sub,inner_sub_left] at h₁
  rw [inner_sub_right] at h₂
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (⟪perturbing Q v,u⟫_ℂ) _) hc').trans ?_
  rw [mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Gauge.Room
end Critical.Shield.Method.Vary
