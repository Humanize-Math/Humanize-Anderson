import Critical.TransitHeatFarPanel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarPairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
open scoped ENNReal
namespace Room.District

theorem charges {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {f : Z → ℝ} (hf : AEStronglyMeasurable f μ)
   
    {M : ℝ} (hm : 0 ≤ M) (hc : eLpNorm f 16 μ ≤ ENNReal.ofReal M) :
    Cost μ (fun z => f z^2) (M * (μ.real univ)^(7/16:ℝ)) := by
  let D := M * (μ.real univ)^(7/16:ℝ)
  have hd : 0 ≤ D := by unfold D; positivity
  have hh : eLpNorm f ((2:ℕ):ℝ≥0∞) μ ≤ ENNReal.ofReal D := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num :
      ((2:ℕ):ℝ≥0∞) ≤ 16) hf).trans ?_
    unfold D
    rw [ENNReal.ofReal_mul hm,← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top μ univ)]
    refine mul_le_mul hc ?_ bot_le bot_le
    norm_num
  have hi : MemLp f ((2:ℕ):ℝ≥0∞) μ := ⟨hf,hh.trans_lt ENNReal.ofReal_lt_top⟩
  have hi' := hi.integrable_norm_pow (by decide)
  have he : (fun z => ‖f z‖^2) = (fun z => f z^2) := by ext z; simp
  rw [← he]
  refine ⟨hi',?_⟩
  have hx := pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hd hh) 2
  rw [hi.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)] at hx
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast] at hx
  have hp : 0 ≤ ∫ z, ‖f z‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hp _),← Real.rpow_mul_natCast hp,
    inv_mul_cancel₀ (by norm_num : ((2:ℕ):ℝ) ≠ 0),Real.rpow_one] at hx
  exact hx

variable {Y : Type} [MeasurableSpace Y] {μ ξ : Measure Y} {f g : Y → ℝ}
    {L D C ρ : ℝ} {close : Prop}

theorem paid (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₀ : ∀ z, 0 ≤ f z) (hg₀ : ∀ z, 0 ≤ g z)
    (hl : 0 ≤ L) (hd : 0 ≤ D)
    (h₁ : Cost μ (fun z => g z^2) L)
    (h₂ : ∃ G, Cost μ G D ∧ ∀ᵐ z ∂μ, f z^2 ≤ G z) :
    Integrable (fun z => g z*f z) μ ∧ (∫ z, g z*f z ∂μ) ≤ L*D := by
  obtain ⟨G,hG,hg'⟩ := h₂
  have hi : Integrable (fun z => f z^2) μ := hG.1.mono' (by simpa only [sq] using hf.mul hf)
    (hg'.mono fun z hz => (Real.norm_of_nonneg (sq_nonneg _)).le.trans hz)
  have hc := (integral_mono_ae hi hG.1 hg').trans hG.2
  have hu := (memLp_two_iff_integrable_sq hf).mpr hi
  have hv := (memLp_two_iff_integrable_sq hg).mpr h₁.1
  refine ⟨hv.integrable_mul hu,?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=g) (g:=f) (.of_forall hg₀) (.of_forall hf₀) (by simpa using hv) (by simpa using hu)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hh
  exact hh.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hl,h₁.2⟩)
    (Real.sqrt_le_iff.mpr ⟨hd,hc⟩) (Real.sqrt_nonneg _) hl)

theorem weighted [IsFiniteMeasure μ] (hμ : μ.real univ ≤ 1) (hξ : ξ ≤ μ)
    (hg : AEStronglyMeasurable g μ) (hl : 0 ≤ L) (hc : eLpNorm g 16 μ ≤ ENNReal.ofReal L) :
    Cost ξ (fun z => g z^2) L := by
  haveI := isFiniteMeasure_of_le μ hξ
  have hc' := charges (hg.mono_measure hξ) hl ((eLpNorm_mono_measure _ hξ).trans hc)
  refine hc'.increase (by positivity) (mul_le_of_le_one_right hl ?_)
  exact Real.rpow_le_one measureReal_nonneg
    ((ENNReal.toReal_mono (measure_ne_top μ _) (hξ _)).trans hμ) (by norm_num)

open Classical in
theorem collect [IsFiniteMeasure μ] (hμ : μ.real univ ≤ 1)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₀ : ∀ z, 0 ≤ f z) (hg₀ : ∀ z, 0 ≤ g z)
    (hl : 0 ≤ L) (hd : 0 ≤ D) (hc : 0 ≤ C)
    (h₁ : eLpNorm g 16 μ ≤ ENNReal.ofReal L)
    (h₂ : District μ (fun z => f z^2) close D C ρ) :
    Integrable (fun z => g z*f z) μ ∧
    (∫ z, g z*f z ∂μ) ≤ 2*L*D + if close then L*C*ρ^(15/16:ℝ) else 0 := by
  obtain ⟨E,hE,hs,hh,hG,hF⟩ := h₂
  have hs₀ : 0 ≤ μ.real E := measureReal_nonneg
  have hn := weighted hμ (Measure.restrict_le_self (s:=Eᶜ)) hg hl h₁
  have he := charges (hg.mono_measure (Measure.restrict_le_self (s:=E))) hl
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h₁)
  have hu : (μ.restrict E).real univ = μ.real E := by
    rw [Measure.real_def,Measure.restrict_apply_univ]; rfl
  rw [hu] at he
  obtain ⟨hi,hj⟩ := paid (hf.mono_measure Measure.restrict_le_self)
    (hg.mono_measure Measure.restrict_le_self) hf₀ hg₀ hl hd hn hG
  obtain ⟨hi',hj'⟩ := paid (hf.mono_measure Measure.restrict_le_self)
    (hg.mono_measure Measure.restrict_le_self) hf₀ hg₀ (by positivity) (by positivity) he hF
  have hI := hi'.add_measure hi
  rw [Measure.restrict_add_restrict_compl hE] at hI
  refine ⟨hI,?_⟩
  rw [← integral_add_compl hE hI]
  by_cases hx : close
  · rw [if_pos hx]
    have hL : L * μ.real E ^ (7/16:ℝ) ≤ L := mul_le_of_le_one_right hl
      (Real.rpow_le_one hs₀ ((ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono (subset_univ _))).trans hμ) (by norm_num))
    have hM := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs₀ hs (by norm_num : (0:ℝ) ≤ 15/16)) (mul_nonneg hl hc)
    rw [show (15/16:ℝ) = 7/16+1/2 by norm_num] at hM ⊢
    rw [Real.rpow_add' hs₀ (by norm_num),← Real.sqrt_eq_rpow] at hM
    linarith only [hj,hj',mul_le_mul_of_nonneg_right hL hd,hM]
  rw [if_neg hx]
  have h₀ : E = ∅ := subset_empty_iff.mp fun _ hz => (hx (hh _ hz)).elim
  rw [h₀,setIntegral_empty,zero_add,← h₀]
  linarith only [hj,mul_nonneg hl hd]

end Room.District

end Gauge
end Critical.Shield.Method.Vary
