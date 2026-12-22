import Critical.ResidualFourth

/-! Eighth moment of the multiplication potential in heat units.
This estimate applies to arbitrary deterministic L² inputs. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance responseRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance responseRawTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Shield.Alarm ProbabilityTheory

def Covered (P : ProbabilityMeasure Ω) (T : Ω → Op) (a : ℝ) :=
  ∃ D, Weight P D a ∧ Density.Bounds D T

def source (t γ : ℝ) (z : Ω) : Op := (t:ℂ) • freeNoise φ W i γ z
def density (t γ : ℝ) (x : UnitTorus) (z : Ω) := (t*γ)^2*‖φ.sample W i.ε z x‖^2

theorem density_meas (t γ : ℝ) : Measurable (Function.uncurry (density φ W i t γ)) := by
  have he : Measurable (fun p : FieldSample × UnitTorus => p.1 p.2) :=
    continuous_eval.measurable
  have hg : Measurable (fun u : UnitTorus × Ω => φ.sample W i.ε u.2 u.1) :=
    he.comp (((φ.measurable_sample W i.ε).comp measurable_snd).prodMk measurable_fst)
  exact measurable_const.mul (hg.norm.pow_const (2:ℕ))

theorem density_bounds (t γ : ℝ) :
    Density.Bounds (density φ W i t γ) (source φ W i t γ) := by
  constructor
  · intro f
    exact ((continuous_const (y := (t:ℂ))).smul (continuous_id (X := H))).measurable.comp (free_meas φ W i γ f)
  intro z f
  refine le_of_eq ?_
  rw [source,freeNoise,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    smul_smul,← Complex.ofReal_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs,← complexL2_integral_norm_sq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [torusMultiplication_coe (φ.sample W i.ε z) f] with x hx
  rw [hx,norm_mul,density]
  ring

private theorem eighth_budget (t g D u : ℝ) :
    (t*g)^8*(4096*(D/u^2)^8) = ((8*D^2*(g^2*t^2/u^4))^2)^2 := by ring

theorem sample_moment (t γ : ℝ) (f : RealTorusL2) {F : Ω → ℝ}
    (hm : Measurable F) (hd : ‖f‖ ≤ D/i.ε^2)
    (hs : ∀ᵐ z ∂μ, F z = (t*γ)^2 * W.evaluate f z ^ 2) :
    Modulation.Energy P (fun z => F z^2) ((8*D^2*amplitudeSq i t γ)^2) := by
  let c := (t*γ)^8
  have he : (fun z => (F z^2)^2) =ᵐ[μ] fun z => c * W.evaluate f z ^ 8 := by
    filter_upwards [hs] with z hz
    rw [hz]
    unfold c
    ring
  obtain ⟨hi,hb⟩ := noise_eight W f
  refine ⟨sq_nonneg _,fun _ => sq_nonneg _,hm.pow_const _,(hi.const_mul c).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul]
  have hr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 8)
    (by norm_num : (0:ℝ) ≤ 4096)
  exact (mul_le_mul_of_nonneg_left (hb.trans hr) (show 0 ≤ c by unfold c;positivity)).trans_eq
    (eighth_budget t γ D i.ε)

set_option maxHeartbeats 65000 in
theorem sample_eq (x : UnitTorus) (t γ : ℝ) :
    ∀ᵐ z ∂μ, density φ W i t γ x z =
      (t*γ)^2 * W.evaluate (initialNoiseTest φ i.positive x) z ^ 2 := by
  filter_upwards [φ.sample_ae W i.positive x] with z hz
  simp only [density,hz,Complex.norm_real,Real.norm_eq_abs,sq_abs,initialNoiseTest]

private theorem slice_meas (D : UnitTorus → Ω → ℝ)
    (hm : Measurable (Function.uncurry D)) (x : UnitTorus) : Measurable (D x) :=
  hm.comp (measurable_const.prodMk measurable_id)

theorem sample_bound (t γ : ℝ) (x : UnitTorus)
    (hd : ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2) :
    Modulation.Energy P (fun z => density φ W i t γ x z^2) ((8*D^2*amplitudeSq i t γ)^2) := by
  have hh : Measurable (density φ W i t γ x) :=
    slice_meas _ (density_meas φ W i t γ) x
  exact sample_moment W i t γ (initialNoiseTest φ i.positive x) hh hd (sample_eq φ W i x t γ)

set_option maxHeartbeats 65000 in
theorem source_covered (t γ : ℝ)
    (hd : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2) :
    Covered P (source φ W i t γ) (8*D^2*amplitudeSq i t γ) := by
  have hp : 0 ≤ 8*D^2*amplitudeSq i t γ := by unfold amplitudeSq; positivity
  have hn (x z) : 0 ≤ density φ W i t γ x z :=
    mul_nonneg (sq_nonneg (t*γ)) (sq_nonneg _)
  exact ⟨density φ W i t γ,⟨hp,density_meas φ W i t γ,hn,
    fun x => sample_bound φ W i t γ x (hd x)⟩,density_bounds φ W i t γ⟩

end Residual

end Critical.Trajectory.FirstContact.Outer
