import PaperAlignment.EarlierDriftPrice
import PaperAlignment.EarlierDriftHeight

/-! One candidate boundary, with the heat coefficients and the missing lower-scale input link compared simultaneously. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


variable {K₂ Z y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


variable {X : TangentV} {r κ : ℝ}
local notation "σ₀" => scaling w A (r₀) X




open Shot
variable {g : EarlierDrift} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator

def driftPrice (g : EarlierDrift) (A : ℝ) (n : ℕ) (u H ε : ℝ) :=
  2*(driftHeight g A n u*H + ε)+(driftDifference g A n u*(2*H) + (ε+ε))

def driftReading (hi : i ≤ endIndex) (X : TangentV) (p : PT) (r κ : ℝ) (T : Op) :=
  tapered (ν₂) (earlierPairFee p r κ)
    (fun u => ‖Reading.report (d.site hi).positive T u‖ / (scaling w A (r₀) X))

variable {d} in
theorem earlier_drift_side {hi : i ≤ endIndex} {e : s.Shot y} (hp : d.Panel hi X)
    (hu : Alarm.Thermal.Slender y) (hl : (ind i) ≤ s.grid.firstFace y)
    (p : PT) {R H ε : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H)
    (h₁ : MeasurePreserving Prod.fst μ ν₀)
    (h₂ : MeasurePreserving Prod.snd μ ν₀)
    {Y : (ℕ → Ω) → ℝ} (hY : Bound ν₀ 256 Y ε)
    (hY' : ∀ᵐ z ∂ν₀, let b := d.site hi
      pulseLoss (d.point e).S b.S (g.L*A^2) A g.γ*(b.S*‖d.current hi hi X z‖) ≤
        (scaling w A (r₀) X)*Y z)
    (hc : let C₀ := pulsePrice (d.point e).S (d.site hi).S (g.L*A^2) A g.κ
      C₀*(2*A^25+5)^4 * (2*(A^2*(A^2*Real.exp y)))^4 ≤ A^(n*2*5+127))
    (hv : Bound ν₀ 128 (hp.paired p (Real.exp y) g.κ)
      (radialCost g.hκ*(Real.exp y)^4*(A^n*H/(scaling w A (r₀) X)))) :
    let T := d.current hi hi X
    let S := d.room.self_of_nhds.safe (ind i)
    let W₀ (z : (ℕ → Ω) × (ℕ → Ω)) := d.driftReading hi X p (Real.exp y) g.κ (T z.1-T z.2)
    Bound (μ.restrict (S ×ˢ S)) 128 W₀
      (radialCost (half_pos g.hκ)*(Real.exp y)^4*
        (Real.exp (-(g.κ/6*(R/Real.exp y)))*(2*(A^n*H)/(scaling w A (r₀) X)))) →
    ∃ V : ((ℕ → Ω) × (ℕ → Ω)) → ℝ, Bound (μ.restrict (S ×ˢ S)) 128 V
      (driftPrice g A n (R/Real.exp y) H ((scaling w A (r₀) X)*ε)) ∧ ∀ᵐ z ∂μ.restrict (S ×ˢ S),
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus), g.columns d.room.self_of_nhds hl e.bound
        (s.scheduled d.fit d.small hi).arc e.arc R u z.1 z.2) →
      ‖d.pointOld e hi X z.1 p - d.pointOld e hi X z.2 p‖ ≤ V z := by
  intro T S W₀ hW
  let b := d.site hi
  let a := d.point e
  let φ₀ := pulsePrice a.S b.S (g.L*A^2) A g.κ
  let ψ₀ := pulseLoss a.S b.S (g.L*A^2) A g.γ
  have ha := a.positive
  have hb := b.positive
  have hσ : 0 < (scaling w A (r₀) X) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hφ : 0 ≤ φ₀ := by unfold φ₀ pulsePrice; positivity
  have hψ : 0 ≤ ψ₀ := by unfold ψ₀ pulseLoss; positivity
  obtain ⟨h₃,h₄⟩ := earlier_drift_prices g (d.fit.positive.le.trans d.fit.low)
    (Real.exp_pos _) hφ hH hσ hc ((hv.lift _ h₁).mono_measure Measure.restrict_le_self) hW
  have h₅ := (hY.limit (by decide : 128 ≤ 256)).scale (scaling w A (r₀) X)
  rw [Real.norm_of_nonneg hσ.le] at h₅
  have h₆ := (h₅.lift _ h₁).mono_measure (Measure.restrict_le_self (s:=S ×ˢ S))
  have h₇ := (h₅.lift _ h₂).mono_measure (Measure.restrict_le_self (s:=S ×ˢ S))
  have h₈ := ((h₃.add h₆ (by decide)).scale 2).add (h₄.add (h₆.add h₇ (by decide))
    (by decide)) (by decide)
  rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h₈
  have hm : MeasurableSet S := d.room.self_of_nhds.safe_meas (s.scheduled d.fit d.small hi).bound
  refine ⟨_,h₈,?_⟩
  filter_upwards [ae_restrict_mem (hm.prod hm),ae_restrict_of_ae (h₁.quasiMeasurePreserving.ae hp.actual),
    ae_restrict_of_ae (h₁.quasiMeasurePreserving.ae hY'),
    ae_restrict_of_ae (h₂.quasiMeasurePreserving.ae hY')] with z hz hv hY₁ hY₂ hcols
  have he : hp.paired p (Real.exp y) g.κ z.1 =
      d.driftReading hi X p (Real.exp y) g.κ (T z.1) := by
    unfold Panel.paired driftReading
    congr 1
    funext u
    rw [hv u,Set.indicator_of_mem (show z.1 ∈ d.room.self_of_nhds.safe (ind i) from hz.1)]
    rfl
  refine (earlier_drift_change (d:=d) (e:=e) (p:=p) (hi:=hi) hR hu hl hcols X hσ).trans ?_
  simp only [Function.comp_apply,smul_eq_mul,he]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hY₁) (by norm_num))
    (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hb.le) hψ).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add hY₁ hY₂

end Board
end Gauge
end Critical.Shield.Method.Vary