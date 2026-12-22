import Critical.SpatialRestartFourthRemote

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticSolveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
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


theorem cost_neg (s κ : ℝ) (u : UV) : cost s κ (-u) = cost s κ u := by
  simp only [cost,W,map_neg,norm_neg]

theorem cost_sub (s κ : ℝ) (u v : UV) :
    cost s κ (u-v) ≤ cost s κ u + cost s κ v := by
  rw [sub_eq_add_neg, ← cost_neg s κ v]
  exact cost_add s κ _ _

theorem cost_split {u v t : UV} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ x, W x s κ u ≤ p*W x s κ v + q*W x s κ t) :
    cost s κ u ≤ p*cost s κ v + q*cost s κ t := by
  have hc := (continuous_const (y := p)).mul (W_cts s κ v)
  have hc' := (continuous_const (y := q)).mul (W_cts s κ t)
  have he := (four_mono (hc.add hc') (fun x => W_nn x s κ u) h).trans (four_add hc hc')
  rwa [four_scale (W_cts s κ v) hp,four_scale (W_cts s κ t) hq] at he

def behind (a : Course (Space Ω) m) (j : ℕ) (s : ℝ) (z : Space Ω)
    (v : UnitTorusDomain) :=
  (a.pre (lastAt a.r j (s^2*(ticks a)^2))).A z v

def excess (a : Course (Space Ω) m) (j : ℕ) (s : ℝ) (z : Space Ω)
    (v : UnitTorusDomain) :=
  (a.pre j).A z v - behind a j s z v

theorem excess_cost (h : Channel a W₀ j w M hG)
    (hs : 0 < s) (v : UnitTorusDomain) :
    cost s κ (excess a j s z v) ≤ leak q (ticks a) * (cost s κ v / s^2) :=
  cost_remote h.base h.plan h.bound hs v

theorem behind_cost (h : Channel a W₀ j w M hG)
    (hs : 0 < s) (v : UnitTorusDomain) :
    cost s κ (behind a j s z v) ≤
      cost s κ ((a.pre j).A z v) + leak q (ticks a) * (cost s κ v / s^2) := by
  refine le_trans ?_ (add_le_add le_rfl (excess_cost (z:=z) h hs v))
  simpa only [excess,sub_sub_cancel] using cost_sub s κ ((a.pre j).A z v) (excess a j s z v)

theorem behind_solve (o : Optic (Space Ω) β)
    (h : Channel a W₀ j w M hG) (hr : Small r)
    (h₀ : a.τ ≤ r^2) (h₁ : r^2 ≤ w^2) (v : UnitTorusDomain) :
    ∀ x, W x r o.ξ v ≤ 6*o.C/β * W x r o.ξ (heat a.a (r^2/2) v) +
      (2/β*r^2) * W x r o.ξ (behind a j r z v) := by
  obtain ⟨y,hy⟩ := h.retain hr.pos h₀ h₁
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (n := 2) h.plan.one)) le_rfl
  have hg := (o.green hr hG y z (hy.symbol.trans h.symbol) hy.time (hy.ready z)).2
  intro x
  have hh := solve_bound hG y z (hy.symbol.trans h.symbol) hr.pos hy.time
    (o.smooth hr o.hi (le_max_right _ _)) hg v x
  rw [hy.symbol,hy.time,hy.phase] at hh
  exact hh

theorem cost_recovered (o : Optic (Space Ω) β)
    (h : Channel a W₀ j w M hG) (hr : Small r)
    (h₀ : a.τ ≤ r^2) (h₁ : r^2 ≤ w^2) (v : UnitTorusDomain)
    (hl : (2/β)*leak q (ticks a) ≤ 1/2) :
    cost r o.ξ v / r^2 ≤ 2*(6*o.C/β * (cost r o.ξ (heat a.a (r^2/2) v) / r^2) +
      (2/β) * cost r o.ξ ((a.pre j).A z v)) := by
  have hp := hr.pos
  have hβ := q.beta
  have hc := o.hc
  have hx := cost_split (by positivity) (by positivity)
    (behind_solve (z:=z) o h hr h₀ h₁ v)
  have hb := behind_cost (κ:=o.ξ) (z:=z) h hp v
  have he := hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 2/β*r^2)))
  have ht := mul_le_mul_of_nonneg_right hl (cost_nn r o.ξ v)
  rw [div_le_iff₀ (by positivity)]
  have heq : r^2*(cost r o.ξ v / r^2) = cost r o.ξ v :=
    mul_div_cancel₀ _ (by positivity)
  have heq' : r^2*(cost r o.ξ (heat a.a (r^2/2) v) / r^2) =
      cost r o.ξ (heat a.a (r^2/2) v) := mul_div_cancel₀ _ (by positivity)
  linarith only [he,ht,congrArg (fun x => (2/β*leak q (ticks a))*x) heq,
    congrArg (fun x => (6*o.C/β)*x) heq']

end Critical.Shield.Spatial.Quartic
