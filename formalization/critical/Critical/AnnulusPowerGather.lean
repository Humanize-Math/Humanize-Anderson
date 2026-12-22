import Critical.AnnulusPowerDense
import Critical.TangentThermalSensorWidth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance powerSixteenGatherFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

theorem physical16 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Surface16 ζ₀ W φ m B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η C : ℝ}, 0 < η → 0 < C →
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
        (_v : Gauge W φ m B (-w.1)) {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
        A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ → t < -β*(-w.1) →
        Trajectory.Body.Safe β J (-w.1) w.2.1 →
        Through (s.rolling (-w.1) w.2.1) P t R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(8*ζ₀.val)*A) ∧
          ∀ z ∉ E, PowerArc16 (h.contact hj ht) z (A^η) C := by
  obtain ⟨l,hsc,hin⟩ := (hc.and
    (all_inward W φ m 2 (by norm_num) hf hh hb hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  intro η C hη hC
  obtain ⟨M,hd⟩ := eventually_atTop.mp (hJ.and (measured_arc16 (hsc J) (half_pos hη) hC))
  filter_upwards [eventually_ge_atTop M] with A ha s w h v j t hj ht hl he hy hv hp
  obtain ⟨h₁,h₂⟩ := hd _ (ha.trans hl)
  have hv := v.valid hv
  have hi := h₁ _ (record_length v.pos w.2.1) hv
  obtain ⟨E,hE,hp',hh⟩ := h₂ h v hj ht rfl hl he hy hv hi hp
  refine ⟨E,hE,hp'.trans (Real.exp_le_exp.mpr ?_),?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hl (Spatial.Deep.depth_pos ζ₀).le]
  intro z hz
  intro f h₀
  exact (hh z hz f h₀).mono (mul_le_mul_of_nonneg_right
    (power16_compare (by linarith only [s.large]) hl he hη) (sq_nonneg _))

theorem gather16 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Surface16 ζ₀ W φ m B)
    (hp : Clipping W φ (64*ζ₀.val) B) (K : ℝ) (hw : sensorWidth W φ m B K ≤ m.C)
    (hloc : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η C : ℝ}, 0 < η → 0 < C →
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
        (_v : Gauge W φ m B (-w.1)) {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
        A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ → t < -β*(-w.1) →
        Trajectory.Body.Safe β J (-w.1) w.2.1 →
        h.AgreesAt j → Through (s.rolling (-w.1) w.2.1) P t R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
          ∀ z ∉ E, h.Gather16 hj ht z (A^η) C := by
  have hw' := watch16 W φ q hb zero_lt_one K (le_max_left 0 (historyExponent m+22))
    hw hloc hf hc hp hT hh hδ hu
  filter_upwards [hw',physical16 W φ m hb hf hc hT hh hδ hu] with R hr hr'
  filter_upwards [hr,hr'] with J hj hj'
  intro η D hη hD
  filter_upwards [hj hη,hj' hη hD] with A he ha s w h v j t hk ht hl hf hy hx hag hr
  have hh : s.grid.logPoint j ≤ t := ht.1
  obtain ⟨E,hE,hp',he'⟩ := he h v hk hl hf (hh.trans_lt hy) hx hag
    (fun i hi y ht hu => hr i hi y ht (hu.trans hh))
  obtain ⟨F,hF,hq',hf'⟩ := ha h v hk ht hl hf hy hx hr
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans ?_,?_⟩
  · have hb : 1+1 ≤ Real.exp (ζ₀.val*A) := by
      linarith only [s.large,Real.add_one_le_exp (ζ₀.val*A),mul_le_mul_of_nonneg_right ζ₀.property s.pos.le]
    have hx : Real.exp (-(8*ζ₀.val)*A) ≤ Real.exp (-(6*ζ₀.val)*A) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_nonneg (Spatial.Deep.depth_pos ζ₀).le s.pos.le]
    refine (add_le_add hp' (hq'.trans hx)).trans ?_
    rw [← two_mul,show (2:ℝ)=1+1 by norm_num]
    exact (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  intro z hz
  exact ⟨he' z (fun he => hz (.inl he)),hf' z (fun hf => hz (.inr hf))⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
