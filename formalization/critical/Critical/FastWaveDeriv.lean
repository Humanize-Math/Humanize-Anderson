import Critical.FastWaveLip

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastWaveDerivInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State}

def clampError (x : State) (z : ℕ → Ω) :=
  s.clamp x z - x.2.1 * constantMode (Seed.copy W 0) z

def clampMark (b : ℝ → State) (r : ℝ) (z : ℕ → Ω) :=
  deriv (fun u => s.clamp (b u) z) r

theorem scalar_mark {F : ℝ → Ω → ℝ} {K : ℝ≥0}
    (hm : ∀ t, Measurable (F t))
    (hl : ∀ z, LipschitzOnWith K (fun t => F t z) (Icc 0 1)) (hr : r ∈ Ioo (0:ℝ) 1) :
    Measurable (fun z => deriv (fun u => F u z) r) := by
  let S := {z | DifferentiableAt ℝ (fun u => F u z) r}
  have hs : MeasurableSet S := by
    have he := (Meter.Tight.scalar_set (fun t _ => hm t) hl).preimage
      ((measurable_const (a := r)).prodMk measurable_id)
    simpa only [preimage_setOf_eq,hr,true_implies,id_eq,S] using he
  let D (t : ℝ) (z : Ω) := slope (fun u => F u z) r t
  refine measurable_of_tendsto_metrizable' (f := fun t => S.indicator (D t)) (𝓝[≠] r)
    ?_ (tendsto_pi_nhds.mpr ?_)
  · intro t
    refine Measurable.indicator ?_ hs
    simp only [D,slope_def_field]
    exact ((hm t).sub (hm r)).div_const _
  intro z
  by_cases hz : DifferentiableAt ℝ (fun u => F u z) r
  · have hh := hasDerivAt_iff_tendsto_slope.mp hz.hasDerivAt
    simpa only [indicator_of_mem (show z ∈ S from hz),D] using hh
  rw [deriv_zero_of_not_differentiableAt hz]
  simpa only [indicator_of_not_mem (show z ∉ S from hz)] using
    (tendsto_const_nhds (f := 𝓝[≠] r) (x := (0:ℝ)))

theorem clamp_regularity (hb : ∀ t ∈ Icc (0:ℝ) 1, Inside N (b t))
    (hl : ∃ K : ℝ≥0, LipschitzOnWith K (fun t => (b t).2.1) (Icc 0 1)) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → ∀ᵐ z ∂(Seed.product P : Measure (ℕ → Ω)),
      HasDerivAt (fun t => s.clamp (b t) z) (s.clampMark b r z) r := by
  obtain ⟨K,hK⟩ := s.clamp_path hb hl
  have he := Meter.Tight.scalar_ae (μ := (Seed.product P : Measure (ℕ → Ω)))
    (fun t _ => s.clamp_measurable (b t)) hK
  filter_upwards [he] with r hr h₀
  filter_upwards [hr] with z hz
  exact (hz h₀).hasDerivAt

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

theorem clamp_square (hx : Inside N x) :
    Integrable (fun z => s.clampError x z ^2) law₀ ∧
      (∫ z, s.clampError x z ^2 ∂law₀) ≤ Alarm.Mass.price (capLimit B N) x.2.1 N := by
  refine Meter.Noise.exceptional (Seed.copy W 0) s.clamp_rare
    ((s.clamp_measurable x).sub (measurable_const.mul
      ((Seed.copy W 0).measurable_evaluate _))) ?_ ?_
  · filter_upwards [s.clamp_exact] with z hz he
    exact sub_eq_zero.mpr (hz he x hx)
  exact ae_of_all _ fun z => by rw [clampError,sub_add_cancel]; exact s.clamp_bound x z

theorem clamp_square_mark (hb : ∀ t ∈ Icc (0:ℝ) 1, Inside N (b t))
    (hl : ∃ K : ℝ≥0, LipschitzOnWith K (fun t => (b t).2.1) (Icc 0 1))
    (hr : r ∈ Ioo (0:ℝ) 1) (h₀ : HasDerivAt (fun t => (b t).2.1) l r) (q₀ : ℝ) :
    let E := fun z => q₀*s.clampMark b r z - q₀*l*η₀ z
    Integrable (fun z => E z ^2) law₀ ∧
      (∫ z, E z ^2 ∂law₀) ≤ Alarm.Mass.price
        (|q₀| *(thresholdSlope N B*|l|)) (q₀*l) N := by
  obtain ⟨K,hK⟩ := s.clamp_path hb hl
  have hc : Measurable (s.clampMark b r) :=
    scalar_mark (fun t => s.clamp_measurable (b t)) hK hr
  refine Meter.Noise.exceptional (Seed.copy W 0) s.clamp_rare
    ((measurable_const.mul hc).sub (measurable_const.mul
      ((Seed.copy W 0).measurable_evaluate _))) ?_ ?_
  · filter_upwards [s.clamp_exact] with z hz he
    have hh : HasDerivAt (fun u => s.clamp (b u) z) (l*η₀ z) r :=
      (h₀.mul_const (η₀ z)).congr_of_eventuallyEq
        ((show ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 from Icc_mem_nhds hr.1 hr.2).mono
          fun u hu => hz he _ (hb u hu))
    change q₀*s.clampMark b r z - q₀*l*η₀ z = 0
    rw [clampMark,hh.deriv,mul_assoc,sub_self]
  refine ae_of_all _ fun z => ?_
  change |q₀*s.clampMark b r z - q₀*l*η₀ z + q₀*l*η₀ z| ≤ _
  rw [sub_add_cancel,abs_mul]
  exact mul_le_mul_of_nonneg_left (s.clamp_deriv_bound hb hr h₀ z) (abs_nonneg _)

end Gauge
end Critical.Shield.Method.Vary

