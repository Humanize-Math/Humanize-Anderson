import PaperAlignment.FixedResponse
import PaperAlignment.FixedAt

/-! Restore the missing tape set and estimate the two signed integrals
using a common motion and a single local heat-kernel budget. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}


open Tangent Lens Lens.Annular
variable {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "E₀" => h.safe (g.grid.firstFace (-N/100))
local notation "ν" => (Measure.restrict ν₀ (E₀))

theorem ref_local_size (v : Input) (U : (ℕ → Ω) → Operator)
    (ht : t₀ ≤ 1) {k : Grid 4} (hk : lowProbe k) {C : ℝ} (hC : 0 ≤ C)
    (hinput : ∀ z, ∀ k : Grid 4, lowProbe k →
      ∀ᵐ u ∂(volume : Measure UnitTorus), ‖p.refInput h hx₀ z k u‖ ≤ C) (z : ℕ → Ω) :
    |p.testDifferential h hx₀ v (p.shiftedJet h v U) k z| ≤
      (195^2*C^2)*sizeKernel (c₀) (p.terminal h v (p.shiftedJet h v U) z) := by
  have hfac : |(refSum t₀ (kinetic x₀) k)^2 * (c₀).base^2| ≤ 195^2 := by
    have hs : (c₀).base ≤ t₀ := (cutoffGreenSymbol_le_time zero_lt_one).trans_eq (p.scan_time h)
    rw [← mul_pow,abs_pow,abs_mul,abs_of_pos (c₀).base_pos]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (c₀).base_pos.le)
      ((mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
        ((le_div_iff₀ (Mass.pos (-N/100))).mp (ref_symbol hx₀ ht hk))) _
  rw [p.ref_response,abs_mul,mul_assoc (195^2)]
  exact mul_le_mul hfac (local_pair (c₀) hC _ _ (hinput z k hk)) (abs_nonneg _) (sq_nonneg _)

theorem ref_weighted_local {F B' : (ℕ → Ω) → ℝ} {k : Grid 4} (ht : t₀ ≤ 1)
    (hk : lowProbe k) {L : ℝ} (hl : 0 ≤ L)
    (hm : AEStronglyMeasurable (fun z => |F z|) ν)
    (hf : eLpNorm (fun z => |F z|) 16 ν ≤ ENNReal.ofReal L)
    (hi : IntegrableOn (fun z => F z * p.testActual h hx₀ v k z) (E₀) ν₀)
    (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    {d : MotionData g U} (hc : d.Read B' (fun z => F z • p.atFunctional h hx₀ k z))
    {C : ℝ} (hC : 0 ≤ C)
    (hinput : ∀ z, ∀ k : Grid 4, lowProbe k →
      ∀ᵐ u ∂(volume : Measure UnitTorus), ‖p.refInput h hx₀ z k u‖ ≤ C)
    (ho : Local (c₀) ν (p.terminal h v (p.shiftedJet h v U)) D) :
    |∫ z in (E₀), F z*p.testActual h hx₀ v k z ∂ν₀| ≤
      195^2*C^2*(L*D)+Real.exp (-A) := by
  obtain ⟨hg,hg'⟩ := ho _ hm (fun z => abs_nonneg _) hl hf
  refine safe_cancel (h.safe_meas p.bound) hs hc.cancel.1 hc.cancel.2 hc.integrable
    hc.bound hi hg hg' (by positivity) ?_
  intro z
  change |F z*p.testActual h hx₀ v k z + F z*p.atFunctional h hx₀ k z (U z)| ≤ _
  rw [← mul_add,p.ref_add,abs_mul,mul_left_comm _ |F z|]
  exact mul_le_mul_of_nonneg_left (p.ref_local_size h hx₀ v U ht hk hC hinput z) (abs_nonneg _)


variable (hmatrix : ∀ᶠ u in 𝓝 w, Allows β u x₀)
include b hmatrix in
theorem ref_local (ha : N ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, g.Room u) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hm : p.Transport h U)
    {C : ℝ} (hC : 0 ≤ C)
    (hinput : ∀ z, ∀ k : Grid 4, lowProbe k →
      ∀ᵐ u ∂(volume : Measure UnitTorus), ‖p.refInput h hx₀ z k u‖ ≤ C)
    (ho : Local (c₀) ν (p.terminal h v (p.shiftedJet h v U)) D)
    {L : ℝ} (hl : 1 ≤ L)
    (hf : eLpNorm (fun z => |p.atCentered x₀ w z|) 16 ν₀ ≤ ENNReal.ofReal L) :
    p.AtReference h hx₀ v (195^2*C^2*(L*D)+Real.exp (-A)) := by
  obtain ⟨d,h₁,h₂⟩ := p.common_motion h b hx₀ ha hm
  have h₀ : t₀ ≤ 1 := p.shot_unit
  constructor
  · intro k hk
    have hc : d.Read (p.atMatrix x₀ k w) (fun z => (1:ℝ) • p.atFunctional h hx₀ k z) := by
      simpa only [one_smul] using h₁ k hk
    have hi := (p.fixed_screen_square h b hx₀ hmatrix ha hw hv hk (F:=fun _ => 1)
      measurable_const (fun _ => by rw [abs_one]; exact one_le_pow₀ b.account.one)).1
    have hf' : eLpNorm (fun _ => |(1:ℝ)|) 16 ν ≤ ENNReal.ofReal L := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      rw [abs_one,eLpNorm_const' _ (by norm_num) (by norm_num),measure_univ,ENNReal.one_rpow]
      simpa using ENNReal.ofReal_le_ofReal hl
    simpa only [one_mul] using p.ref_weighted_local h hx₀ h₀ hk
      (zero_le_one.trans hl) aestronglyMeasurable_const hf' hi hs hc hC hinput ho
  · have hi := (p.fixed_screen_square h b hx₀ hmatrix ha hw hv (k:=0) (Or.inl rfl)
      (p.fixed_screen_centered_meas h hx₀) (p.fixed_screen_centered_bound h b hx₀ ha)).1
    exact p.ref_weighted_local h hx₀ h₀ (Or.inl rfl) (zero_le_one.trans hl)
      (p.fixed_screen_centered_meas h hx₀).abs.aestronglyMeasurable
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hf) hi hs h₂ hC hinput ho


end Shot
end Gauge
end Critical.Shield.Method.Vary
