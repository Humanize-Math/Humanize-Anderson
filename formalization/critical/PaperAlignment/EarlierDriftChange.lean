import PaperAlignment.EarlierDriftEnergy

/-! The dependence cost of the old part separates into an exponentially damped weighted energy, the low-scale input variation, and a residual. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


local notation "UV" => UnitTorusL2
variable {d} in
theorem earlier_drift_single {hi : i ≤ endIndex} {e : s.Shot y} {g : EarlierDrift}
    {z z' : ℕ → Ω} {p : PT} {R : ℝ}
    (hu : Alarm.Thermal.Slender y)
    (hl : (ind i) ≤ s.grid.firstFace y)
    (h : ∀ u ∈ ({p.1,p.2} : Set UnitTorus),
      g.columns d.room.self_of_nhds hl e.bound
        (s.scheduled d.fit d.small hi).arc e.arc R u z z') :
    let b := d.site hi
    let a := d.point e
    let input (v : ℕ → Ω) (u : UnitTorus) := returned a b v (normalPulse a u)
    let pair (v : ℕ → Ω) (T : Op) := ((a.S^3*b.base^2:ℝ):ℂ)*⟪input v p.1,T (input v p.2)⟫_ℂ
    ∀ (T : Op) {σ : ℝ}, 0 < σ →
    let W := tapered (ν₂) (earlierPairFee p (Real.exp y) g.κ)
      (fun u => ‖Reading.report b.positive T u‖ / σ)
    ‖pair z' T‖ ≤ σ * (pulsePrice a.S b.S (g.L*A^2) A g.κ *
      W) + pulseLoss a.S b.S (g.L*A^2) A g.γ * (b.S*‖T‖) := by
  intro b a input pair T σ hσ W
  have ha := a.positive
  have hb := b.positive
  have he : Real.exp (-(g.γ*A^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg g.hγ.le (sq_nonneg _)))
  obtain ⟨f,hf,huf⟩ := (h p.1 (by simp)).2.1
  obtain ⟨u,hg,hv⟩ := (h p.2 (by simp)).2.1
  rw [show g.L*A^3 = g.L*A^2*A by ring] at hf hg huf hv
  have hh := earlier_leg_perturb (Shot.warm_pos b.positive) (Real.exp_pos _) hu.1 g.hκ
    hf hg huf hv he T
  unfold pair
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ a.S^3*b.base^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (pow_nonneg ha.le 3)
    (sq_nonneg _))).trans ((leg_price ha hb hσ (Shot.Tariff.right b)
      (Real.sqrt_nonneg _) (norm_nonneg _) (Real.exp_pos _).le (earlier_report_tapered hb T p
        (Real.exp y) g.κ hσ)
      (show b.S*‖T‖ ≤ σ*((b.S*‖T‖)/σ) by rw [mul_div_cancel₀ _ hσ.ne'])).trans_eq ?_)
  unfold pulsePrice pulseLoss W
  rw [mul_add,mul_left_comm σ (_*Real.exp _) (_/σ),mul_div_cancel₀ _ hσ.ne']

variable {d} in
theorem earlier_drift_change {hi : i ≤ endIndex} {e : s.Shot y} {g : EarlierDrift}
    {z z' : ℕ → Ω} {p : PT} {R : ℝ} (hR : 0 ≤ R)
    (hu : Alarm.Thermal.Slender y)
    (hl : (ind i) ≤ s.grid.firstFace y)
    (h : ∀ u ∈ ({p.1,p.2} : Set UnitTorus),
      g.columns d.room.self_of_nhds hl e.bound
        (s.scheduled d.fit d.small hi).arc e.arc R u z z') :
    let b := d.site hi
    let a := d.point e
    let input (v : ℕ → Ω) (u : UnitTorus) := returned a b v (normalPulse a u)
    let pair (v : ℕ → Ω) (T : Op) := ((a.S^3*b.base^2:ℝ):ℂ)*⟪input v p.1,T (input v p.2)⟫_ℂ
    ∀ (X : TangentV) {σ : ℝ}, 0 < σ →
    let W (T : Op) := tapered (ν₂) (earlierPairFee p (Real.exp y) g.κ)
      (fun u => ‖Reading.report b.positive T u‖ / σ)
    let T := d.current hi hi X
    let δ := Real.exp (-(g.α*(R/Real.exp y)))
    let φ := pulsePrice a.S b.S (g.L*A^2) A g.κ
    let ψ := pulseLoss a.S b.S (g.L*A^2) A g.γ
    ‖d.pointOld e hi X z p-d.pointOld e hi X z' p‖ ≤
      2*(σ * (φ*(W (T z)*δ)) + ψ * (b.S*‖T z‖)) +
      (σ * (φ*W (T z-T z')) + ψ * (b.S*‖T z-T z'‖)) := by
  intro b a input pair X σ hσ W T δ φ ψ
  have hh := earlier_drift_price_pair (d:=d) (p:=p) (hi:=hi) (e:=e) hR hu hl h (T z) hσ
  have hh' := earlier_drift_single (d:=d) (p:=p) (hi:=hi) (e:=e) hu hl h (T z-T z') hσ
  rw [d.old_pair e hi X z p,d.old_pair e hi X z' p]
  change ‖pair z (T z)-pair z' (T z')‖ ≤ _
  rw [show pair z (T z)-pair z' (T z') = pair z (T z)-pair z' (T z) + pair z' (T z-T z') by
    unfold pair
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub];abel]
  exact (norm_add_le _ _).trans (add_le_add hh hh')

#print axioms earlier_drift_change
end Board
end Gauge
end Critical.Shield.Method.Vary