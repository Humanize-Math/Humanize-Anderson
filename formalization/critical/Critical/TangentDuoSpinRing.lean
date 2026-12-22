import Critical.TangentDuoSpinVolume
import Critical.TangentDuoCell
import Critical.AnnulusFreeQuad

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinRingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical



namespace Shot

open Metric
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (μ₀) (μ₀)


open Tangent.Even Tangent.FreeSum
attribute [local fun_prop] continuous_physicalHeatVector
local notation "Atom" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator
local instance spinRingVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

private theorem spin_ratio {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (hu : r ≤ 1)
    (har : a ≤ r) (hd : r ≤ a*(1+r)) : ‖(r/a)^2-1‖ ≤ 3*r := by
  have hh : 1 ≤ r/a := (one_le_div ha).mpr har
  have hh' : r/a ≤ 1+r := (div_le_iff₀' ha).mpr hd
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (one_le_pow₀ hh))]
  nlinarith only [pow_le_pow_left₀ (div_pos hr ha).le hh' 2,
    mul_le_mul_of_nonneg_left hu hr.le]

theorem spin_ring_bound (p : s.Shot y) (h : s.Room w)
    {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {T : (ℕ → Ω) → Op}
    (hm : AEStronglyMeasurable T μ)
    (hb : ∀ t, Bound μ 128 (fun z => p.cubeEntry h (T z) t) K)
    {r a ℓ : ℝ} (hr : 0 < r) (ha : 0 < a) (hu : r ≤ 1) (har : a ≤ r)
    (hd : r ≤ a*(1+r)) (hl : 0 ≤ ℓ) (ht : ℓ*r ≤ 1/2) (x : UnitTorus) :
    Bound μ 128 (fun z => (r/a)^2 * (r^8)⁻¹ *
      (∫ t in cube a ℓ x, (p.cubeEntry h (T z) t).re) - p.cubeIntegral h r ℓ (T z) x)
        (11*r*(2*ℓ)^4*K) := by
  let f (z : Op × Atom) := (p.cubeEntry h z.1 z.2).re
  let F (z : (ℕ → Ω) × Atom) := f (T z.1,z.2)
  have hf : Continuous f := by
    unfold f cubeEntry physicalHeatSmoothedKernel
    fun_prop
  have hm' (ν : Measure Atom) (hν : IsProbabilityMeasure ν) :
      AEStronglyMeasurable F (μ.prod ν) :=
    hf.comp_aestronglyMeasurable
      ((hm.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (ν:=ν))).prodMk
        measurable_snd.aestronglyMeasurable)
  have hK := (hb (x,x)).pos
  have hz (E : Set Atom) := Bound.set_average (ρ:=volume) (by decide : 128 ≠ (0:ℕ)) hK hm'
    (fun t => (hb t).major (hb t).measured.re
      (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (Complex.abs_re_le_norm _))) E
  let I := cube a ℓ x
  let U := cube r ℓ x \ I
  have hI : volume.real I ≤ r^8*(2*ℓ)^4 := (measureReal_mono (spin_cube_mono har hl x)).trans_eq
    (spin_cube_volume hr hu hl ht x)
  have hU : volume.real U ≤ 8*r*r^8*(2*ℓ)^4 := spin_cube_ring ha har hu
    (by nlinarith only [hd,mul_le_mul_of_nonneg_right har hr.le]) hl ht x
  have h₁ := ((hz I).scale ((r^8)⁻¹)).scale ((r/a)^2-1)
  have h₂ := (hz U).scale ((r^8)⁻¹)
  have h₃ := h₁.sub h₂ (by decide)
  have h₄ : ‖(r/a)^2-1‖*(‖(r^8)⁻¹‖*(volume.real I*K)) +
      ‖(r^8)⁻¹‖*(volume.real U*K) ≤ 11*r*(2*ℓ)^4*K := by
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (r^8)⁻¹)]
    refine (add_le_add (mul_le_mul (spin_ratio hr ha hu har hd)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hI hK) (by positivity))
      (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU hK) (by positivity))).trans_eq ?_
    field_simp
    ring
  convert h₃.mono h₄ using 1
  funext z
  have hi : Integrable (fun t => f (T z,t)) volume :=
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he := integral_diff (spin_cube_meas a ℓ x) hi.integrableOn (spin_cube_mono har hl x)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,F,f,U,I,cubeIntegral]
  unfold f at he
  rw [he]
  ring

end Shot
end Gauge
end Critical.Shield.Method.Vary
