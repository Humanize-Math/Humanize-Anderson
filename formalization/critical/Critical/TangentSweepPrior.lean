import Critical.SpatialTotalPlaced
import Critical.TangentSweepAlarm
import Critical.MeterSensorPhysical

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepPriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot Alarm.OffBall Spatial.Gate
variable [StandardBorelSpace Ω] [Nonempty Ω]


def SweepThin (h : s.Room w) (z : ℕ → Ω) (k n : ℕ) (γ : ℝ) :=
  Spatial.Gate.Sparse (fun i => h.frozenMask i z) (diameterAt s) k n (rangeFactor s)
    (Real.exp (γ*A)^2)

theorem sweep_interior (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ 2*β) (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (γ : ℝ), 0 < γ ∧ ∀ᶠ A in atTop,
      ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      (_v : Gauge W φ m B (-w.1)) {k : ℕ} (_hk : k ≤ s.grid.k), A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
      s.grid.logPoint k < -β*(-w.1) → Trajectory.Body.Safe β J (-w.1) w.2.1 →
      Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint k) R →
      ∃ E, (ν₀).real E ≤ 2*Real.exp (-(6*ζ₀.val)*A) ∧
        ∀ z ∉ E, h.SweepThin z k n γ := by
  obtain ⟨K',hK,hm',hk⟩ := MeanPath.sweep_alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K' < 1/100 := by
    have hh : q.setup.δ ≤ 2*β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((uniform_closed W φ m 2 (by norm_num) hf hb hT).and
    (sweep_all_inward W φ m 2 (by norm_num) hf hh hb hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨e,he,_⟩ := hpeel J
  have hα : 0 ≤ 64*ζ₀.val := by have := Spatial.Deep.depth_pos ζ₀; positivity
  obtain ⟨κ,hκ,hp'⟩ := he.stopped_tests (by norm_num) hb hf hα hc hT hh hK hk' hm'
  have hcost : 6*ζ₀.val+10 ≤ 64*ζ₀.val := by linarith only [ζ₀.property]
  obtain ⟨M,hd⟩ := eventually_atTop.mp (hJ.and hp')
  obtain ⟨n,γ,hγ,ha⟩ := early_activity (J:=J) W φ m hf.profiles hb hκ
    (by have := Spatial.Deep.depth_pos ζ₀; positivity : (0:ℝ) ≤ 6*ζ₀.val) hcost
  refine ⟨n,γ,hγ,?_⟩
  filter_upwards [ha hγ le_rfl,eventually_ge_atTop M] with A hact ha' s w h v k hk hl he hw hx hr
  obtain ⟨hi,hp⟩ := hd _ (ha'.trans hl)
  have hlen := v.at_length w.2.1
  have hv := v.valid hx
  have hh := (s.through v w.2.1 hl he hw).mp hr
  obtain ⟨hk',hv'⟩ := aligned_endpoint v hl he hk hw
  obtain ⟨h₁,_⟩ := hp hlen hv (hi _ hlen hv) hh hk' hv'.le
  have hy : h.AgreesAt k := fun j hj => h.stage_eq (hj.trans_le hk).le
  have hi := h.agreed_test v hk hl he hw hy h₁
  obtain ⟨F,_,hF,hz⟩ := hact h v hk hl he hw hx hi
  refine ⟨F,hF,?_⟩
  intro z hnot j hj x
  obtain ⟨t,ht,hu⟩ := (hz z hnot).1 j hj x
  refine ⟨t,ht,fun i hi hs => hu i hi (hs.trans ?_)⟩
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) ?_ _)
    (s.grid.pos (i+1)).le
  exact pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hγ.le)) _

end Room
end Gauge
end Critical.Shield.Method.Vary
