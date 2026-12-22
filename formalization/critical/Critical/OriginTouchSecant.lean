import Critical.OriginTouchLimit

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchSecantFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchSecantTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 530000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

open Shield.RollingNoise

def quotient (ε h : ℝ) (z : Ω) :=
  h⁻¹ • (φ.sample W (ε*Real.exp (-h)) z - φ.sample W ε z)

theorem chord_bound (hr : 0 < r) (hi : r < i.ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[≠] 0,
      eLpNorm (fun z => ‖quotient φ W i.ε h z‖) ((12:ℕ):ℝ≥0∞) μ ≤ ENNReal.ofReal B := by
  obtain ⟨K,hK,hl⟩ := field_tail φ hr W
  let L := ‖-i.ε‖+1
  have hp : 0 < L := by unfold L; positivity
  refine ⟨(1+1026*Real.exp 1)*(K*L)*Real.sqrt ((12:ℕ):ℝ),by positivity,?_⟩
  have hm : HasDerivAt (fun x : ℝ => i.ε * Real.exp (-x)) (-i.ε) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).neg.exp.const_mul i.ε)
  have ht : Tendsto (fun h => h⁻¹ • (i.ε*Real.exp (-h)-i.ε))
      (𝓝[≠] (0:ℝ)) (𝓝 (-i.ε)) := by simpa using hm.tendsto_slope_zero
  have hu : Tendsto (fun h => i.ε*Real.exp (-h))
      (𝓝[≠] (0:ℝ)) (𝓝 i.ε) := by
    simpa only [neg_zero,Real.exp_zero,mul_one] using
      (hm.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ)))
  filter_upwards [self_mem_nhdsWithin,ht.norm.eventually
    (ge_mem_nhds (show ‖-i.ε‖ < L by unfold L;linarith)),
    hu.eventually (isOpen_Ioo.mem_nhds (show i.ε ∈ Set.Ioo r 1 from ⟨hi,i.small⟩))]
      with h hne hb huv
  let F z := ‖quotient φ W i.ε h z‖
  have hf : Measurable F := (((φ.measurable_sample W (i.ε*Real.exp (-h))).sub
    (φ.measurable_sample W i.ε)).const_smul h⁻¹).norm
  refine eLpNorm_le_of_gaussian_envelope_tail μ hf (fun z => norm_nonneg (quotient φ W i.ε h z))
    (mul_pos hK hp) (by norm_num : (1:ℝ) ≤ 1026) ?_ (by decide)
  intro x hx
  let u : Range r := ⟨i.ε*Real.exp (-h),huv.1.le,huv.2.le⟩
  let v : Range r := ⟨i.ε,hi.le,i.small.le⟩
  have hv : u ≠ v := by
    intro he
    have hh : i.ε*Real.exp (-h)=i.ε := congrArg Subtype.val he
    have hh' := mul_left_cancel₀ i.positive.ne' (hh.trans (mul_one _).symm)
    exact hne (neg_eq_zero.mp (Real.exp_injective (hh'.trans Real.exp_zero.symm)))
  refine le_trans (measure_mono ?_) (hl u v hv x hx)
  intro z hz
  change K*L*x < ‖h⁻¹ • (φ.sample W u z - φ.sample W v z)‖ at hz
  change K*dist u v*x < _
  change ‖h⁻¹ • ((u:ℝ)-(v:ℝ))‖ ≤ L at hb
  rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (show h ≠ 0 from hne))] at hb
  rw [norm_smul,norm_inv,lt_inv_mul_iff₀ (norm_pos_iff.mpr (show h ≠ 0 from hne))] at hz
  rw [Subtype.dist_eq,dist_eq_norm]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb hK.le) (zero_le_one.trans hx)).trans_eq (by ring)) hz

theorem secant_envelope (hr : 0 < r) (hi : r < i.ε)
    (hL : 1 ≤ i.length) (hL' : 16416 ≤ Real.exp i.length)
    (hφ : i.ε * (2*(φ.radius+3)) < 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ h : ℝ in 𝓝[≠] 0, ∃ Λ : Ω → ℝ, Bulk P Λ A ∧
      (∀ z, ‖φ.sample W i.ε z‖ ≤ Λ z) ∧ (∀ z, ‖quotient φ W i.ε h z‖ ≤ Λ z) := by
  obtain ⟨B,hB,hb⟩ := peak_moment φ W (by decide : 0 < (12:ℕ))
  obtain ⟨C,hC,hc⟩ := chord_bound φ W i hr hi
  let t := Real.sqrt i.length
  have ht : 0 < t := Real.sqrt_pos.mpr i.length_pos
  have hv := hb hL hL' hφ ht (inv_pos.mpr ht) (by
    change t⁻¹*t ≤ _;rw [inv_mul_cancel₀ ht.ne'];norm_num)
  let A := 1+B*(t/i.ε^2)+C
  have ha : 1 ≤ A := le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) hC
  refine ⟨A,ha,?_⟩
  filter_upwards [hc] with h hh
  let X z := ‖φ.sample W i.ε z‖
  let Y z := ‖quotient φ W i.ε h z‖
  have hx : Measurable X := (φ.measurable_sample W i.ε).norm
  have hy : Measurable Y := (((φ.measurable_sample W (i.ε*Real.exp (-h))).sub
    (φ.measurable_sample W i.ε)).const_smul h⁻¹).norm
  have he : peak φ W i t t⁻¹ = X := by
    funext z;unfold X peak;rw [mul_inv_cancel_left₀ ht.ne']
  rw [he] at hv
  let F : Ω → ℝ := fun _ => 1
  let Λ := F+X+Y
  have h₀ (z) : 0 ≤ X z := norm_nonneg _
  have h₁ (z) : 0 ≤ Y z := norm_nonneg _
  have eq (z) : 1+X z+Y z = Λ z := rfl
  refine ⟨Λ,bulk_of ha ((measurable_const.add hx).add hy) (fun z => ?_) ?_,
    fun z => ?_,fun z => ?_⟩
  · rw [← eq]
    linarith only [h₀ z,h₁ z]
  · have hu' : eLpNorm F ((12:ℕ):ℝ≥0∞) μ = ENNReal.ofReal 1 := by
      unfold F
      rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
      simp
    have hf : Measurable F := measurable_const
    refine (eLpNorm_add_le (hf.add hx).aestronglyMeasurable hy.aestronglyMeasurable
      (by norm_num)).trans ((add_le_add
        ((eLpNorm_add_le hf.aestronglyMeasurable hx.aestronglyMeasurable
          (by norm_num)).trans (add_le_add hu'.le hv)) hh).trans ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_add (by positivity) hC]
    exact ENNReal.ofReal_le_ofReal (le_self_pow₀ ha (by decide))
  · rw [← eq]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (h₁ z))
  · rw [← eq]
    exact le_add_of_nonneg_left (add_nonneg zero_le_one (h₀ z))
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

