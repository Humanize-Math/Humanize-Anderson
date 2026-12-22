import Critical.TransitArcTurnRead
import Critical.TransitArcLoopUnheat

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcTurnDuoInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance arcTurnDuoProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

variable {v : ℂ} {ε : ℝ}


variable {U V : Tap → Slot Ω} [IsFiniteMeasure μ]
local notation "π₄" => Measure.prod (ν) (ν)

theorem angular_change (h : Line μ U) (hv : Line μ V) (hs : 0 < s) {k : I}
    (hk : frequency k ≤ 128) (l : I) :
    ‖angular (fun i => Feed.marked μ (bands V) i l - Feed.marked μ (bands U) i l) k‖ ≤
      2048*bill s (pulse₂ μ V - pulse₂ μ U) := by
  let D (z : Ends × Ends) := duo μ V V z - duo μ U U z
  have hd : Continuous D := (continuous_duo hv hv).sub (continuous_duo h h)
  let c (z : Ends × Ends) := D z * χ l (z.2.1-z.1.2)
  let q (z : Ends × Ends) := z.1.1-z.2.2
  have hq : Continuous q := continuous_fst.fst.sub continuous_snd.snd
  have hy : Continuous c := hd.mul
    ((char_cont l).comp (continuous_snd.fst.sub continuous_fst.snd))
  have hw : Continuous (fun z => charWeight s (q z)) := by unfold charWeight;fun_prop
  let f (i : I) (z : Ends × Ends) := c z * χ i (q z)
  have hi (i : I) : Integrable (f i) (π₄) :=
    (hy.mul ((char_cont i).comp hq)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let w (X : Tap → Slot Ω) (i : I) (z : Ends × Ends) :=
    phase i l z.1 * (phase l i z.2 * duo μ X X z)
  have ht {X : Tap → Slot Ω} (hx : Line μ X) (i : I) : Integrable (w X i) (π₄) := by
    have hc (r s : I) : Continuous (phase r s) :=
      (Complex.continuous_conj.comp ((continuous_unitTorusOperatorModeFn r).comp continuous_fst)).mul
        ((continuous_unitTorusOperatorModeFn s).comp continuous_snd)
    exact (((hc i l).comp continuous_fst).mul (((hc l i).comp continuous_snd).mul
      (continuous_duo hx hx))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (i : I) : Feed.marked μ (bands V) i l - Feed.marked μ (bands U) i l =
      ∫ z, f i z ∂(π₄) := by
    rw [Feed.marked,Feed.marked,line_duo h h,line_duo hv hv]
    change (∫ z, w V i z ∂(π₄)) - (∫ z, w U i z ∂(π₄)) = _
    rw [← integral_sub (ht hv i) (ht h i)]
    apply integral_congr_ae
    filter_upwards with z
    unfold w f c q D
    rw [← mul_assoc,← mul_assoc (phase i l z.1),phase_cross]
    ring
  have hsum : Integrable (fun z => f k z + f (-k) z) (π₄) := (hi k).add (hi (-k))
  have hz : Integrable (fun z => 2 * f 0 z) (π₄) := (hi 0).const_mul (2:ℂ)
  simp only [angular,he]
  rw [← integral_add (hi k) (hi (-k)),← integral_const_mul,
    ← integral_sub hsum hz,bill,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (hsum.sub hz).norm
    ((continuous_const.mul (hw.mul hd.norm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ?_)
  intro z
  change ‖f k z + f (-k) z - 2*f 0 z‖ ≤ 2048*(charWeight s (q z)*‖D z‖)
  rw [show f k z + f (-k) z - 2*f 0 z =
      (χ k (q z) + χ (-k) (q z) - 2*χ 0 (q z))*c z by unfold f;ring,
    norm_mul,show ‖c z‖ = ‖D z‖ by unfold c;rw [norm_mul,compactTorusCharacter_norm,mul_one],
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((second_mode _ k hk).trans
    (mul_le_mul_of_nonneg_left (char_weight hs _).2.1 (by norm_num))) (norm_nonneg _)

end Warm
end Critical.Tangent.Cubic
