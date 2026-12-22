import Critical.AnnulusFreeGradientSixteenth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientFreeSixteenLowerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


private theorem weighted_eighth (κ a r : ℝ) (x : UnitTorus) (u : V) :
    ∀ᵐ z ∂ν, ‖weightedColumn (2*a) r x u z‖ ^ 8 =
      Real.exp (-(48*(κ-a))*(dist z x/r)) * ‖weightedColumn (2*κ) r x u z‖^8 := by
  filter_upwards [torusMultiplication_coe (Spatial.Fourth.radial (2*a) r x) u,
    torusMultiplication_coe (Spatial.Fourth.radial (2*κ) r x) u] with z h₁ h₂
  rw [weightedColumn,weightedColumn,h₁,h₂,norm_mul,norm_mul,mul_pow,mul_pow,← mul_assoc]
  simp only [Spatial.Fourth.radial,ContinuousMap.coe_mk,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  ring_nf

theorem ScaledSixteenth.lower {a : ℝ} (hk : 0 < κ) (ha : 2*a ≤ κ) (hr : 0 < r)
    (h : ScaledSixteenth u x κ r Z) :
    let f := fun y => ‖weightedColumn (2*a) r x u y‖^8
    Integrable f ν ∧
    (∫ y, f y ∂ν) ≤ Real.sqrt (decayVolume (show 0 < 48*κ by positivity)) * (Z/r^3)^4 := by
  obtain ⟨hi,ht⟩ := h
  let f : UnitTorus → ℝ := fun z => Real.exp (-(48*(κ-a))*(dist z x/r))
  let v := weightedColumn (2*κ) r x u
  let g : UnitTorus → ℝ := fun z => ‖v z‖^8
  have hf : Continuous f := by unfold f; fun_prop
  have hf' : MemLp f 2 ν :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      ((hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have he' : Integrable (fun z => g z ^ 2) ν := by simpa only [g,← pow_mul] using hi
  have hg' : MemLp g 2 ν :=
    (memLp_two_iff_integrable_sq ((Lp.stronglyMeasurable v).norm.pow 8).aestronglyMeasurable).mpr he'
  have h₀ : (fun z => ‖weightedColumn (2*a) r x u z‖ ^ 8) =ᵐ[ν]
      (fun z => f z * g z) := weighted_eighth κ a r x u
  refine ⟨(hf'.integrable_mul hg').congr h₀.symm,?_⟩
  rw [integral_congr_ae h₀]
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=f) (g:=g) (.of_forall fun _ => (Real.exp_pos _).le)
    (.of_forall fun _ => pow_nonneg (norm_nonneg _) _)
    (by simpa using hf') (by simpa using hg')
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hs
  have hk' : 0 < 48*κ := by positivity
  have hu : (∫ z, f z^2 ∂ν) ≤ decayVolume hk'*r^4 := by
    refine le_trans ?_ (decayVolume_bound hk' hr x)
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      ((show Continuous _ from by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) ?_
    filter_upwards with z
    dsimp only [f]
    rw [sq,← Real.exp_add,Real.exp_le_exp,dist_comm x]
    have hn : 0 ≤ dist z x/r := div_nonneg dist_nonneg hr.le
    linarith only [mul_le_mul_of_nonneg_right ha hn]
  have hg : (∫ z, g z^2 ∂ν) ≤ (Z/r^3)^8/r^4 := by simpa only [g,← pow_mul] using ht
  refine hs.trans ((mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hg)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul (decayVolume_nn _),Real.sqrt_div (by positivity),
    show (Z/r^3)^8 = ((Z/r^3)^4)^2 by ring,Real.sqrt_sq (by positivity)]
  have hs₀ : Real.sqrt (r^4) ≠ 0 := by positivity
  field_simp
  ring

theorem ScaledSixteenth.eighth {a Y : ℝ} (hk : 0 < κ) (ha : 2*a ≤ κ) (hr : 0 < r)
    (h : ScaledSixteenth u x κ r Z)
    (hZ : Real.sqrt (decayVolume (show 0 < 48*κ by positivity)) * Z^4 ≤ Y^4) :
    ScaledEighth u x a r Y := by
  obtain ⟨hi,ht⟩ := h.lower hk ha hr
  refine ⟨hi,ht.trans ?_⟩
  rw [div_pow,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hZ (by positivity)

end Gauge.Room
end Critical.Shield.Method.Vary
