import Critical.AnnulusPowerJourney

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}




theorem lights16 (hG : matrixCube G (1/8)) (v : UnitTorusDomain) (t : ℝ) (i : ℕ) :
    Tendsto (fun n => l2 (reads hG v t (i+n))) atTop (𝓝 (v:UV)) := by
  let α := matrixHeat G hG
  have hh : Tendsto (fun n => stage t (i+n)) atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)).comp
      (tendsto_atTop_mono (f := fun n : ℕ => n)
        (g := fun n => i+n) (fun n => Nat.le_add_left _ _) tendsto_id)
    exact tendsto_const_nhds.div_atTop hh
  have h₀ : Tendsto (fun n => stage t (i+n) * ‖α.D v‖) atTop (𝓝 0) := by
    simpa using hh.mul_const ‖α.D v‖
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ h₀)
  intro n
  have he : l2 (reads hG v t (i+n)) = heat α (stage t (i+n)) v :=
    Lp.ext ((l2_ae _).trans (value_ae hG (stage_pos t (i+n)) v))
  rw [he,norm_sub_rev,show (v:UV)-heat α (stage t (i+n)) v =
      green α (stage t (i+n)) (α.D v) by
        exact sub_eq_iff_eq_add'.mpr (Fourth.fundamental α (stage_pos _ _) v)]
  exact Fourth.green_size α (stage_pos _ _) _

theorem fatou16 {U : ℕ → Field} (h : Tendsto (fun n => l2 (U n)) atTop (𝓝 u))
    {D : ℝ} (hD : 0 ≤ D) (hh : ∀ n, mass16 (U n) ≤ D) :
    Integrable (fun x => ‖u x‖^16) ν ∧ (∫ x, ‖u x‖^16) ≤ D := by
  obtain ⟨p,_,hp⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  let b := fun n x => ENNReal.ofReal (‖U (p n) x‖^16)
  have he : (∫⁻ x, ENNReal.ofReal (‖u x‖^16) ∂ν) ≤ ENNReal.ofReal D := by
    have hs : ∀ n, Measurable (b n) := by intro n;unfold b;fun_prop
    refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le hs).trans ?_)
    · filter_upwards [hp,ae_all_iff.mpr (fun n => l2_ae (U (p n)))] with x he hf
      have ha : Tendsto (fun n => U (p n) x) atTop (𝓝 (u x)) := by
        exact he.congr' (Eventually.of_forall hf)
      exact (ENNReal.tendsto_ofReal (ha.norm.pow 16)).liminf_eq.ge
    refine liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall ?_))
    intro n
    unfold b
    rw [← ofReal_integral_eq_lintegral_ofReal (ci (by fun_prop))
      (Eventually.of_forall fun _ => by simp)]
    exact ENNReal.ofReal_le_ofReal (hh (p n))
  have hn : (0 : UnitTorus → ℝ) ≤ᵐ[ν] (fun x => ‖u x‖^16) :=
    Eventually.of_forall fun _ => by simp
  have hi : Integrable (fun x => ‖u x‖^16) ν :=
    ⟨((Lp.stronglyMeasurable u).norm.pow 16).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at he
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hD).mp he⟩

end Critical.Shield.Spatial.Quartic
