import Critical.TransitArcCellSame

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellClippedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}


variable {f g : H₀} {x' : State} {d : ℝ} {a₁ a₂ : UnitTorus}


local notation "Z₀" => Tape 0


namespace Room
variable {s} (h : s.Room (-N,x,0)) (h' : s.Room (-N,x',0))

private def clipRadius (A x : ℝ) := max (-A) (min A x)

private theorem clipped_change {a g h A : ℝ} (ha : 0 < a) (hg : a ≤ g) (hh : a ≤ h)
    (hA : 0 ≤ A) (x : ℝ) : |clipRadius A (g*x) - clipRadius A (h*x)| ≤ A/a*|g-h| := by
  by_cases hx : |x| ≤ A/a
  · have hl := (abs_max_sub_max_le_max (-A) (min A (g*x)) (-A) (min A (h*x)))
    refine hl.trans (max_le ?_ ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)))
    · rw [sub_self,abs_zero]; positivity
    · rw [sub_self,abs_zero]; positivity
    rw [← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hc : A < |x| *a := (div_lt_iff₀ ha).mp (lt_of_not_ge hx)
  have hu {b : ℝ} (hb : a ≤ b) : A ≤ b*|x| :=
    hc.le.trans ((mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq (mul_comm _ _))
  have he : clipRadius A (g*x) = clipRadius A (h*x) := by
    have hu₁ := hu hg
    have hu₂ := hu hh
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx] at hu₁ hu₂
      rw [clipRadius,clipRadius,min_eq_left hu₁,min_eq_left hu₂]
    rw [abs_of_nonpos hx,mul_neg] at hu₁ hu₂
    exact (max_eq_left ((min_le_right _ _).trans (le_neg.mpr hu₁))).trans
      (max_eq_left ((min_le_right _ _).trans (le_neg.mpr hu₂))).symm
  rw [he,sub_self,abs_zero]
  positivity


private theorem initial_pair (i j : Cutoff) (c v : ℝ) (d e : Modes.Kinetic) {p : ℝ}
    (hB : 0 ≤ B) (ha : 0 < p) (hi : p ≤ coupling i.strength i.ε)
    (hj : p ≤ coupling j.strength j.ε) (he : i.ε = j.ε) (z : Z₀) :
    ‖(base i B c d 0).V z - (base j B v e 0).V z‖ ≤
      B/i.ε^2/p * |coupling i.strength i.ε - coupling j.strength j.ε| + |c-v| := by
  change ‖-initialEffectivePotential B i.strength i.ε (c-1) (z 0) -
    -initialEffectivePotential B j.strength j.ε (v-1) (z 0)‖ ≤ _
  rw [he] at hi ⊢
  rw [neg_sub_neg,norm_sub_rev,initialEffectivePotential,initialEffectivePotential]
  change ‖torusMultiplicationCLM (L := 1) _ - torusMultiplicationCLM (L := 1) _‖ ≤ _
  rw [← map_sub,torusMultiplicationCLM_apply,sub_sub_sub_comm]
  apply (torusMultiplication_norm_le _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  simp only [ContinuousMap.sub_apply,ContinuousMap.const_apply,← Complex.ofReal_sub,
    sub_sub_sub_cancel_right]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simp only [clampedPotential,ContinuousMap.coe_mk,neg_div,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact clipped_change ha hi hj (div_nonneg hB (sq_nonneg _)) _
  · rw [Complex.norm_real,Real.norm_eq_abs]

theorem firstDeck_dist (z : Z₀) :
    ‖(h.play 0 0).V z - (h'.play 0 0).V z‖ ≤
      B/(Real.exp (-N))^2/(1/Real.sqrt N) * |x.2.1-x'.2.1| + |x.1-x'.1| := by
  have hh := initial_pair h.data.i h'.data.i h.data.c h'.data.c h.data.kinetic h'.data.kinetic
    (s.start 0).hb.le (one_div_pos.mpr (Real.sqrt_pos.mpr s.pos)) h.coupling_lower h'.coupling_lower
    (h.epsilon.trans h'.epsilon.symm) z
  change ‖(h.play 0 0).V z - (h'.play 0 0).V z‖ ≤
    B/h.data.i.ε^2/(1/Real.sqrt N) * |h.data.g-h'.data.g| + |h.data.c-h'.data.c| at hh
  rwa [h.epsilon,h.point_eq.2.1,h'.point_eq.2.1,h.point_eq.1,h'.point_eq.1] at hh

end Room
end Gauge
end Critical.Shield.Method.Vary
