import Critical.ScoreRamp
import Critical.ScoreExclusion
import Critical.ScoreClosed
import Critical.RollingSwitch

/-! At the right endpoint of an integer parameter cell we use a
one-sided limit, while retaining the original measurement schedule. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Reset (IncomingFacts)
variable {v : Gauge W φ m B M} {x : State}

theorem ramp_through (hu : IncomingFacts W φ m B J R N) (hn : N ≤ A)
    (hj : 0 < J) (hn' : 64*J < N) (hr : 40 ≤ R)
    (he : M = (⌊A⌋₊:ℝ)+1) (hx : Trajectory.Body.Safe β J M x)
    (hy : y ≤ -β*M) (hv : Through (v.sample x) P y R) :
    ∀ᶠ t in 𝓝[<] M,
      A ≤ t ∧ ⌊t⌋₊ = ⌊A⌋₊ ∧ Trajectory.Body.Safe β J t (ramp M x t) ∧
        Through (s.rolling t (ramp M x t)) P y (2*R) := by
  have hl := (Nat.lt_floor_add_one A).trans_eq he.symm
  have hp := switch_grid (g := s) hu hn he hx hy le_rfl hv
  have hq := (hp.extend (S := 11/10*R) (by linarith) (by linarith) (by linarith)).through
    (by linarith)
  let D := {t | A ≤ t ∧ t ≤ M ∧ Trajectory.Body.Safe β J t (ramp M x t)}
  have hM : M ∈ D := ⟨hl.le,le_rfl,by rw [ramp_eq x v.pos]; exact hx⟩
  have hc : ContinuousOn (ramp M x) D := fun _ h =>
    (ramp_cont x M (s.pos.trans_le h.1)).continuousWithinAt
  have he' : Through (s.rolling M (ramp M x M)) P y (19/20*(2*R)) := by
    rw [ramp_eq x v.pos]
    intro i hi t ht ht'
    exact (hq i hi t ht ht').trans (mul_le_mul_of_nonneg_right (by linarith only [hr])
      (s.rolling M x).i.variance_pos.le)
  have he₀ := s.rolling_margin (M := id) (f := ramp M x) continuousOn_id hc
    (fun _ h => h.1) (fun _ h => h.2.1.trans_eq he) (fun _ h => h.2.2)
    (by linarith only [hr] : 0 < 2*R) hM he'
  have ht : ∀ᶠ t in 𝓝[<] M, t ∈ D := by
    have hs := ramp_safe v.pos hj (hn'.trans_le (hn.trans hl.le)) hx
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds hl),
      hs.filter_mono (nhdsWithin_mono M Iio_subset_Iic_self)] with t ht ht' hs
    exact ⟨ht'.le,le_of_lt ht,hs⟩
  have hle : 𝓝[<] M ≤ 𝓝[D] M :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ht)
  filter_upwards [ht,he₀.filter_mono hle,self_mem_nhdsWithin] with t ht hf hm
  refine ⟨ht.1,(Nat.floor_eq_iff (s.pos.le.trans ht.1)).mpr
    ⟨(Nat.floor_le s.pos.le).trans ht.1,?_⟩,ht.2.2,hf⟩
  exact lt_of_lt_of_eq hm he

end Gauge
end Critical.Shield.Method.Vary
