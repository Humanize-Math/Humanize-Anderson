import Critical.TransitHeatFarMean
import Critical.ClockThermalIntegrate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarHeatInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open TwoLoop.Physical TwoLoop.Return LinearFlow Tangent LinearFlow.Meter
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (s.grid.firstFace y)
variable {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}

private theorem strip_frequency {k : Grid 4} (hk : lowProbe k) : massiveFrequency 1 k ≤ 129 := by
  rcases hk with rfl | ⟨i,j,hk|hk⟩
  · have hh : massiveFrequency 1 0 = 1 := by simp [massiveFrequency,periodicFrequency,squareSum]
    rw [hh]
    norm_num
  · rw [hk]
    change 1 + squareSum (periodicFrequency 1 (Difference.direction i j)) ≤ _
    linarith only [Difference.direction_bound i j]
  · have hi (d : Grid 4) : massiveFrequency 1 (-d) = massiveFrequency 1 d := by
      simp only [massiveFrequency,frequency,squareSum,periodicFrequency,gridPoint,Pi.neg_apply,
        Int.cast_neg,mul_neg,neg_mul,neg_sq]
    rw [hk,hi]
    change 1 + squareSum (periodicFrequency 1 (Difference.direction i j)) ≤ _
    linarith only [Difference.direction_bound i j]


variable {k : Grid 4}


theorem warm_local {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
    (ht' : a.S ≤ 1) (hk : lowProbe k) (T : Operator) :
    |obs k T| ≤ (Real.exp 8)^2 * sizeKernel a T := by
  let t := a.S
  have ht := a.positive
  let e := torusOperatorMode 1 k
  let b := Real.exp (t/16*frequency k)
  let f := (b:ℂ) • e
  have hx : torusFourierHeat _ (warm_pos ht).le f = e := by
    unfold f e b
    rw [map_smul,torusFourierHeat_apply_unit_mode,smul_smul,torusHeatSymbol,
      Complex.ofReal_exp,← Complex.exp_add]
    change Complex.exp (_ + -((t/16*frequency k:ℝ):ℂ)) • _ = _
    rw [add_neg_cancel,Complex.exp_zero,one_smul]
  have hb : ∀ᵐ u ∂(volume : Measure UnitTorus), ‖f u‖ ≤ Real.exp 8 := by
    filter_upwards [Lp.coeFn_smul (b:ℂ) e,torusOperatorMode_coe (L:=1) k] with u hu he
    have hc : ‖e u‖ = 1 := by
      unfold e
      rw [he]
      simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]
    unfold f
    rw [hu,Pi.smul_apply,norm_smul,hc,mul_one,Complex.norm_real,Real.norm_of_nonneg
      (Real.exp_pos _).le,Real.exp_le_exp]
    have hf : 1+frequency k ≤ 129 := strip_frequency hk
    unfold t
    linarith only [mul_le_mul_of_nonneg_left hf ht.le,ht']
  have hu := local_pair a (Real.exp_pos _).le T f hb
  dsimp only at hu
  rw [hx,← inner_conj_symm,Complex.conj_re] at hu
  exact hu

theorem speed_local (v : Input) (U : (ℕ → Ω) → Operator)
    (ht : t₀ ≤ 1) (hk : lowProbe k) (z : ℕ → Ω) :
    |p.speedMode h v (p.shiftedJet h v U) k z| ≤
      (195^2*(Real.exp 8)^2)*sizeKernel (a₀) (p.terminal h v (p.shiftedJet h v U) z) := by
  rw [p.speed_eq,abs_mul,mul_assoc]
  exact mul_le_mul (p.thermal_factor h ht hk) (warm_local (a₀) ((p.scan_time h).le.trans ht) hk _)
    (abs_nonneg _) (sq_nonneg _)

theorem weighted_local {F B' : (ℕ → Ω) → ℝ} {k : Grid 4} (ht : t₀ ≤ 1)
    (hk : lowProbe k) {L : ℝ} (hl : 0 ≤ L)
    (hm : AEStronglyMeasurable (fun z => |F z|) ν)
    (hf : eLpNorm (fun z => |F z|) 16 ν ≤ ENNReal.ofReal L)
    (hi : IntegrableOn (fun z => F z * p.actualMode h v k z) (E₀) ν₀)
    (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    {d : MotionData s U} (hc : d.Read B' (fun z => F z • p.modeFunctional h k z))
    (ho : Local (a₀) ν (p.terminal h v (p.shiftedJet h v U)) D) :
    |∫ z in (E₀), F z*p.actualMode h v k z ∂ν₀| ≤
      195^2*(Real.exp 8)^2*(L*D)+Real.exp (-A) := by
  obtain ⟨hg,hg'⟩ := ho _ hm (fun z => abs_nonneg _) hl hf
  refine safe_cancel (h.safe_meas p.bound) hs hc.cancel.1 hc.cancel.2 hc.integrable
    hc.bound hi hg hg' (by positivity) ?_
  intro z
  change |F z*p.actualMode h v k z + F z*p.modeFunctional h k z (U z)| ≤ _
  rw [← mul_add,p.thermal_add,abs_mul,mul_left_comm _ |F z|]
  exact mul_le_mul_of_nonneg_left (p.speed_local h v U ht hk z) (abs_nonneg _)

theorem thermal_local (hw : ∀ᶠ u in 𝓝 w, s.Room u) (ht : t₀ ≤ 1)
    (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hc : p.thermalMotion h U)
    (ho : Local (a₀) ν (p.terminal h v (p.shiftedJet h v U)) D)
    {L : ℝ} (hl : 1 ≤ L)
    (hmeas : AEStronglyMeasurable (fun z => |p.centeredProbe w z|) ν)
    (hbound : eLpNorm (fun z => |p.centeredProbe w z|) 16 ν ≤ ENNReal.ofReal L) :
    p.Physical h v (195^2*(Real.exp 8)^2*(L*D)+Real.exp (-A)) := by
  obtain ⟨d,h₁,h₂⟩ := hc
  constructor
  · intro k hk
    have hc : d.Read (p.observedMode k w) (fun z => (1:ℝ) • p.modeFunctional h k z) := by
      simpa only [one_smul] using h₁ k hk
    have hi : IntegrableOn (fun z => 1 * p.actualMode h v k z) (E₀) ν₀ := by
      simpa only [one_mul] using (p.physical_integrable h hw v k).1
    have hf : eLpNorm (fun _ => |(1:ℝ)|) 16 ν ≤ ENNReal.ofReal L := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      rw [abs_one,eLpNorm_const' _ (by norm_num) (by norm_num),measure_univ,ENNReal.one_rpow]
      simpa using ENNReal.ofReal_le_ofReal hl
    simpa only [one_mul,signedMode] using p.weighted_local h ht hk (zero_le_one.trans hl)
      aestronglyMeasurable_const hf hi hs hc ho
  exact p.weighted_local h ht (Or.inl rfl) (zero_le_one.trans hl)
    hmeas hbound (p.physical_integrable h hw v 0).2 hs h₂ ho


end Gauge.Shot
end Critical.Shield.Method.Vary
