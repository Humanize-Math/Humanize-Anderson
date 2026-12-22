import Critical.AnnulusPowerRemote

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highRescueFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem cost16_neg (s κ : ℝ) (u : UV) : cost16 s κ (-u) = cost16 s κ u := by
  simp only [cost16,W,map_neg,norm_neg]

theorem cost16_sub (s κ : ℝ) (u v : UV) :
    cost16 s κ (u-v) ≤ cost16 s κ u + cost16 s κ v := by
  rw [sub_eq_add_neg, ← cost16_neg s κ v]
  exact cost16_add s κ _ _

theorem cost16_split {u v t : UV} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ x, W x s κ u ≤ p*W x s κ v + q*W x s κ t) :
    cost16 s κ u ≤ p*cost16 s κ v + q*cost16 s κ t := by
  have hc := (continuous_const (y := p)).mul (W_cts s κ v)
  have hc' := (continuous_const (y := q)).mul (W_cts s κ t)
  have he := (sixteen_mono (hc.add hc') (fun x => W_nn x s κ u) h).trans (sixteen_add hc hc')
  rwa [sixteen_scale (W_cts s κ v) hp,sixteen_scale (W_cts s κ t) hq] at he

theorem excess_cost16 (h : Channel a W₀ j w M hG)
    (hs : 0 < s) (v : UnitTorusDomain) :
    cost16 s κ (excess a j s z v) ≤ leak q (ticks a) * (cost16 s κ v / s^2) :=
  cost16_remote h.base h.plan h.bound hs v

theorem behind_cost16 (h : Channel a W₀ j w M hG)
    (hs : 0 < s) (v : UnitTorusDomain) :
    cost16 s κ (behind a j s z v) ≤
      cost16 s κ ((a.pre j).A z v) + leak q (ticks a) * (cost16 s κ v / s^2) := by
  refine le_trans ?_ (add_le_add le_rfl (excess_cost16 (z:=z) h hs v))
  simpa only [excess,sub_sub_cancel] using cost16_sub s κ ((a.pre j).A z v) (excess a j s z v)

theorem cost16_recovered (o : Optic (Space Ω) β)
    (h : Channel a W₀ j w M hG) (hr : Small r)
    (h₀ : a.τ ≤ r^2) (h₁ : r^2 ≤ w^2) (v : UnitTorusDomain)
    (hl : (2/β)*leak q (ticks a) ≤ 1/2) :
    cost16 r o.ξ v / r^2 ≤ 2*(6*o.C/β * (cost16 r o.ξ (heat a.a (r^2/2) v) / r^2) +
      (2/β) * cost16 r o.ξ ((a.pre j).A z v)) := by
  have hp := hr.pos
  have hβ := q.beta
  have hc := o.hc
  have hx := cost16_split (by positivity) (by positivity)
    (behind_solve (z:=z) o h hr h₀ h₁ v)
  have hb := behind_cost16 (κ:=o.ξ) (z:=z) h hp v
  have he := hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 2/β*r^2)))
  have ht := mul_le_mul_of_nonneg_right hl (cost16_nn r o.ξ v)
  rw [div_le_iff₀ (by positivity)]
  have heq : r^2*(cost16 r o.ξ v / r^2) = cost16 r o.ξ v :=
    mul_div_cancel₀ _ (by positivity)
  have heq' : r^2*(cost16 r o.ξ (heat a.a (r^2/2) v) / r^2) =
      cost16 r o.ξ (heat a.a (r^2/2) v) := mul_div_cancel₀ _ (by positivity)
  linarith only [he,ht,congrArg (fun x => (2/β*leak q (ticks a))*x) heq,
    congrArg (fun x => (6*o.C/β)*x) heq']

theorem cost16_shift (hs : Small s) (hr : Small r) (hl : s ≤ r) (hu : r^2 ≤ 3*s^2)
    (ht : 0 < ξ) (hk : 0 < κ) (he : 2*Real.pi*ξ ≤ 2*κ/3)
    (u : UV) :
    cost16 s κ u/s^2 ≤ (3*Real.exp ξ)*(cost16 r ξ u/r^2) := by
  have hp := hs.pos
  have hp' := hr.pos
  simp only [div_eq_inv_mul,←mul_assoc]
  rw [cost16,cost16,← sixteen_scale (W_cts s κ u) (by positivity : 0 ≤ (s^2)⁻¹),
    ← sixteen_scale (W_cts r ξ u) (by positivity : 0 ≤ 3*Real.exp ξ*(r^2)⁻¹)]
  refine sixteen_mono (continuous_const.mul (W_cts _ _ _))
    (fun x => mul_nonneg (by positivity) (W_nn x _ _ _)) (fun x => ?_)
  simpa only [div_eq_inv_mul,←mul_assoc] using scale_shift hs hr hl hu ht hk he x u
end Critical.Shield.Spatial.Quartic
