import PaperAlignment.EarlierDriftReport
import PaperAlignment.EarlierDriftLeg
import PaperAlignment.EarlierPanelBill

/-! Two-centre weighted energy controls the price of changing both earlier heat columns. -/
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
theorem earlier_drift_price_pair {hi : i ≤ endIndex} {e : s.Shot y} {g : EarlierDrift}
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
    ∀ (T : Op) {σ : ℝ}, 0 < σ →
    let W := tapered (ν₂) (earlierPairFee p (Real.exp y) g.κ)
      (fun u => ‖Reading.report b.positive T u‖ / σ)
    let δ := Real.exp (-(g.α*(R/Real.exp y)))
    ‖pair z T - pair z' T‖ ≤ 2*(σ * (pulsePrice a.S b.S (g.L*A^2) A g.κ *
      (W*δ)) + pulseLoss a.S b.S (g.L*A^2) A g.γ * (b.S*‖T‖)) := by
  intro b a input pair T σ hσ W δ
  have ha := a.positive
  have hb := b.positive
  have hA := s.pos
  have hL := g.hL
  have hg := g.hγ
  have hα := g.hα
  have hr := Real.exp_pos y
  have ht := Shot.Tariff.right b
  have he : Real.exp (-(g.γ*A^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have he' : Real.exp (-(g.α*(R/Real.exp y))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hh := ShellBill.earlier_drift_energy (p:=p) hr hu.1 g.hκ
    (by positivity : 0 < g.L*A^3/b.S^2) he (Real.exp_pos _) he'
    (h p.1 (by simp)).2.1 (h p.2 (by simp)).1
      (h p.1 (by simp)).2.2 (h p.2 (by simp)).2.2 T
  have ht₀ := Shot.warm_pos b.positive
  let V := Real.sqrt (Shot.Thermal.energy ht₀ T
    (taperLeg p.1 (Real.exp y) g.κ) (taperLeg p.2 (Real.exp y) g.κ))
  have hW : W*δ = (b.S^3/σ)*(V*δ) := by
    unfold W
    rw [earlier_report_tapered _ T p _ _ hσ,mul_assoc]
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hp := leg_price (L:=g.L*A^2) (κ:=g.κ) (A:=A) ha hb hσ ht (mul_nonneg hV hδ)
    (norm_nonneg T) (Real.exp_pos (-(g.γ*A^2))).le hW
    (show b.S*‖T‖ ≤ σ*((b.S*‖T‖)/σ) by rw [mul_div_cancel₀ _ hσ.ne'])
  have hh' : ‖⟪input z p.1,T (input z p.2)⟫_ℂ - ⟪input z' p.1,T (input z' p.2)⟫_ℂ‖ ≤
      2*((Real.exp g.κ*(g.L*A^3/b.S^2))^2*V*δ +
        3*(g.L*A^3/b.S^2)^2*Real.exp (-(g.γ*A^2))*‖T‖) := hh
  have ht₂ := mul_le_mul_of_nonneg_left hh' (show 0 ≤ a.S^3*b.base^2 by positivity)
  rw [show g.L*A^3 = g.L*A^2*A by ring,mul_assoc _ V δ,
    mul_left_comm (a.S^3*b.base^2) 2] at ht₂
  unfold pair
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ a.S^3*b.base^2 by positivity)]
  refine ht₂.trans (mul_le_mul_of_nonneg_left (hp.trans_eq ?_) (by norm_num))
  unfold pulsePrice pulseLoss
  rw [mul_add,mul_left_comm σ (_*Real.exp _) (_/σ),mul_div_cancel₀ _ hσ.ne']

end Board
end Gauge
end Critical.Shield.Method.Vary