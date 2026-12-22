import Critical.TransitArcVisitInput
import Critical.TransitHeatFarHeat
import Critical.TransitArcIsoOrder

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance visitLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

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
open TwoLoop.Physical TwoLoop.Return LinearFlow
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Shot
variable (p : s.Shot y) (h : s.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (s.grid.firstFace y)
open Lens Lens.Annular LinearFlow.Meter


local notation "ν" => (Measure.restrict ν₀ (E₀))

theorem harmonic_local_size (v : Input) (U : (ℕ → Ω) → Operator)
    (ht : t₀ ≤ 1) {k : Grid 4} (hk : lowProbe k) {C : ℝ} (hC : 0 ≤ C)
    (hinput : ∀ z, ∀ k : Grid 4, lowProbe k →
      ∀ᵐ u ∂(volume : Measure UnitTorus), ‖visitInput (c₀) z k u‖ ≤ C) (z : ℕ → Ω) :
    |p.harmonicResponse h v (p.shiftedJet h v U) k z| ≤
      (195^2*C^2)*sizeKernel (c₀) (p.terminal h v (p.shiftedJet h v U) z) := by
  have hfac : |(refSum t₀ 0 k)^2 * (c₀).base^2| ≤ 195^2 := by
    have hs : (c₀).base ≤ t₀ := (cutoffGreenSymbol_le_time zero_lt_one).trans_eq (p.scan_time h)
    rw [← mul_pow,abs_pow,abs_mul,abs_of_pos (c₀).base_pos]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (c₀).base_pos.le)
      ((mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
        ((le_div_iff₀ (Mass.pos y)).mp (visit_symbol ht hk))) _
  rw [p.harmonic_response,abs_mul,mul_assoc (195^2),← visit_input_heat]
  exact mul_le_mul hfac (local_pair (c₀) hC _ _ (hinput z k hk)) (abs_nonneg _) (sq_nonneg _)

theorem harmonic_weighted_local {F B' : (ℕ → Ω) → ℝ} {k : Grid 4} (ht : t₀ ≤ 1)
    (hk : lowProbe k) {L : ℝ} (hl : 0 ≤ L)
    (hm : AEStronglyMeasurable (fun z => |F z|) ν)
    (hf : eLpNorm (fun z => |F z|) 16 ν ≤ ENNReal.ofReal L)
    (hi : IntegrableOn (fun z => F z * p.harmonicJet h v k z) (E₀) ν₀)
    (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    {d : MotionData s U} (hc : d.Read B' (fun z => F z • p.harmonicFunctional h k z))
    {C : ℝ} (hC : 0 ≤ C)
    (hinput : ∀ z, ∀ k : Grid 4, lowProbe k →
      ∀ᵐ u ∂(volume : Measure UnitTorus), ‖visitInput (c₀) z k u‖ ≤ C)
    (ho : Local (c₀) ν (p.terminal h v (p.shiftedJet h v U)) D) :
    |∫ z in (E₀), F z*p.harmonicJet h v k z ∂ν₀| ≤
      195^2*C^2*(L*D)+Real.exp (-A) := by
  obtain ⟨hg,hg'⟩ := ho _ hm (fun z => abs_nonneg _) hl hf
  refine safe_cancel (h.safe_meas p.bound) hs hc.cancel.1 hc.cancel.2 hc.integrable
    hc.bound hi hg hg' (by positivity) ?_
  intro z
  change |F z*p.harmonicJet h v k z + F z*p.harmonicFunctional h k z (U z)| ≤ _
  rw [← mul_add,p.harmonic_add,abs_mul,mul_left_comm _ |F z|]
  exact mul_le_mul_of_nonneg_left (p.harmonic_local_size h v U ht hk hC hinput z) (abs_nonneg _)


theorem harmonic_local {X : ℝ} (b : s.Account X) (ha : -A ≤ y)
    (ht : t₀ ≤ β/2) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hv : ‖v‖ ≤ Real.exp (10*A))
    (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hm : p.harmonicMotion h U)
    {C : ℝ} (hC : 0 ≤ C)
    (hinput : ∀ z, ∀ k : Grid 4, lowProbe k →
      ∀ᵐ u ∂(volume : Measure UnitTorus), ‖visitInput (c₀) z k u‖ ≤ C)
    (ho : Local (c₀) ν (p.terminal h v (p.shiftedJet h v U)) D)
    {L : ℝ} (hl : 1 ≤ L)
    (hf : eLpNorm (fun z => |p.harmonicFluctuation w z|) 16 ν₀ ≤ ENNReal.ofReal L) :
    p.HarmonicSigned h v (195^2*C^2*(L*D)+Real.exp (-A)) := by
  obtain ⟨d,h₁,h₂⟩ := hm
  have h₀ : t₀ ≤ 1 := p.shot_unit
  rw [← visit_time] at ht
  constructor
  · have hi := (p.harmonic_moment h b ha ht hw hv (.inl rfl)
      (p.harmonicFluctuation_meas w) (p.fluctuation_price b ha ht)).square.1
    exact p.harmonic_weighted_local h h₀ (Or.inl rfl) (zero_le_one.trans hl)
      (p.harmonicFluctuation_meas w).abs.aestronglyMeasurable
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hf) hi hs h₂ hC hinput ho
  · refine ⟨0,fun k hk => ?_⟩
    rw [sub_zero]
    have hc : d.Read (p.harmonic k w) (fun z => (1:ℝ) • p.harmonicFunctional h k z) := by
      simpa only [one_smul] using h₁ k hk
    have hi := (p.harmonic_moment h b ha ht hw hv hk (F:=fun _ => 1)
      measurable_const (fun _ => by rw [abs_one]; exact one_le_pow₀ b.one)).square.1
    have hf' : eLpNorm (fun _ => |(1:ℝ)|) 16 ν ≤ ENNReal.ofReal L := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      rw [abs_one,eLpNorm_const' _ (by norm_num) (by norm_num),measure_univ,ENNReal.one_rpow]
      simpa using ENNReal.ofReal_le_ofReal hl
    simpa only [one_mul,harmonicMean] using p.harmonic_weighted_local h h₀ hk
      (zero_le_one.trans hl) aestronglyMeasurable_const hf' hi hs hc hC hinput ho

end Shot


end Gauge
end Critical.Shield.Method.Vary
