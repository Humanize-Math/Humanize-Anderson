import Critical.FastWaveClamp

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastWaveLipInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def thresholdSlope (N B : ℝ) := capLimit B N / (Real.pi/Real.sqrt N)

theorem clamp_lip {x y : State} (hx : Inside N x) (hy : Inside N y) (z : ℕ → Ω) :
    |s.clamp x z - s.clamp y z| ≤ thresholdSlope N B*|x.2.1-y.2.1| := by
  let V := Seed.copy W 0
  let i := (record s.pos x).i
  let k := (record s.pos y).i
  have hi : coupling i.strength i.ε = x.2.1 := (values s.pos _ hx).2.1
  have hk : coupling k.strength k.ε = y.2.1 := (values s.pos _ hy).2.1
  have hh := Real.sqrt_pos.mpr s.pos
  have h₁ : Real.pi/Real.sqrt N ≤ coupling i.strength i.ε := by
    rw [hi,div_le_iff₀ hh]; exact hx.strength.1
  have h₂ : Real.pi/Real.sqrt N ≤ coupling k.strength k.ε := by
    rw [hk,div_le_iff₀ hh]; exact hy.strength.1
  have hε : i.ε = k.ε := (record_scale s.pos _).trans (record_scale s.pos _).symm
  have he := VaryMatrix.initial_change W φ (record s.pos x).kinetic (record s.pos y).kinetic
    1 1 (s.start x).hb.le (div_pos Real.pi_pos hh) h₁ h₂ hε z
  let A (i : Cutoff) := initialEffectivePotential B i.strength i.ε 0 (φ.sample V i.ε z)
  have he₁ : ‖A i - A k‖ ≤ thresholdSlope N B*|x.2.1-y.2.1| := by
    change ‖-initialEffectivePotential B i.strength i.ε (1-1) (Resampling.field φ V i (restore W z)) -
      -initialEffectivePotential B k.strength k.ε (1-1) (Resampling.field φ V k (restore W z))‖ ≤ _
      at he
    rw [neg_sub_neg,norm_sub_rev,sub_self,abs_zero,add_zero,hi,hk] at he
    dsimp only [V] at he
    rw [restore_field,restore_field] at he
    have hu : i.ε = Real.exp (-N) := record_scale s.pos _
    exact he.trans_eq (by rw [hu];rfl)
  have hn : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  change |(⟪unitVector,A i unitVector⟫_ℂ).re - (⟪unitVector,A k unitVector⟫_ℂ).re| ≤ _
  rw [← Complex.sub_re,← inner_sub_right,← ContinuousLinearMap.sub_apply]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [hn,one_mul]
  exact ((A i-A k).le_opNorm _).trans (by rw [hn,mul_one]; exact he₁)

variable {b : ℝ → State}

theorem clamp_path (hb : ∀ t ∈ Icc (0:ℝ) 1, Inside N (b t))
    (hl : ∃ K : ℝ≥0, LipschitzOnWith K (fun t => (b t).2.1) (Icc 0 1)) :
    ∃ K : ℝ≥0, ∀ z, LipschitzOnWith K (fun t => s.clamp (b t) z) (Icc 0 1) := by
  obtain ⟨K,hK⟩ := hl
  have hp : 0 ≤ thresholdSlope N B := by
    have hv := (s.start 0).hb
    unfold thresholdSlope capLimit
    positivity
  refine ⟨⟨thresholdSlope N B * K, by positivity⟩,fun z => LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t ht r hr
  rw [Real.dist_eq]
  have hh := hK.dist_le_mul t ht r hr
  rw [Real.dist_eq] at hh
  exact (s.clamp_lip (hb t ht) (hb r hr) z).trans
    ((mul_le_mul_of_nonneg_left hh hp).trans_eq (mul_assoc _ _ _).symm)

theorem clamp_deriv_bound (hb : ∀ t ∈ Icc (0:ℝ) 1, Inside N (b t))
    (hr : r ∈ Ioo (0:ℝ) 1) (h₀ : HasDerivAt (fun t => (b t).2.1) l r) (z : ℕ → Ω) :
    |deriv (fun t => s.clamp (b t) z) r| ≤ thresholdSlope N B * |l| := by
  by_cases hh : DifferentiableAt ℝ (fun t => s.clamp (b t) z) r
  · have h₁ := (hasDerivAt_iff_tendsto_slope.mp hh.hasDerivAt).abs
    have h₂ := (hasDerivAt_iff_tendsto_slope.mp h₀).abs.const_mul (thresholdSlope N B)
    refine le_of_tendsto_of_tendsto h₁ h₂ ?_
    have he : ∀ᶠ u in 𝓝[≠] r, u ∈ Icc (0:ℝ) 1 :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
    filter_upwards [he] with u hu
    simp only [slope_def_field,abs_div]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (s.clamp_lip (hb u hu) (hb r (Ioo_subset_Icc_self hr)) z) (abs_nonneg _)
  rw [deriv_zero_of_not_differentiableAt hh,abs_zero]
  have hv := (s.start 0).hb
  unfold thresholdSlope capLimit
  positivity

end Gauge
end Critical.Shield.Method.Vary

