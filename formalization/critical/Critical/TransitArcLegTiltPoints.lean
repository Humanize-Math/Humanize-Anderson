import Critical.TransitArcLegTailKernel
import Critical.TransitArcLegTiltTwin
import Critical.AnnulusBallRadius
import Critical.JointOffTriple

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegTiltPointsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}

variable {i j : Fin b.n} {r : ℝ} {hr : 0 < r}

local notation "μ₂" => (Measure.prod μ₀ μ₀)

open Shield.Method
open scoped ScoreNoise
variable {S : Set UnitTorus}
local notation "vol₀" => (volume : Measure UnitTorus)

variable {T : localNoise univ → Op}

open Tangent.Even.Pieces

variable [StandardBorelSpace Ω] {x y : UnitTorus}

variable {C α ξ M : ℝ}


open Shield.Alarm.OffBall.Source
variable {γ : ℝ} {p₀ q₀ : UnitTorus}

theorem TailKernel.point (h : TailKernel W hr Q w A N M ξ C α) (hw : 0 < w)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (hf : TailWindow C α ξ κ N) (p q : UnitTorus) :
    Bound μ₀ 4 (fun v => physicalHeatSmoothedKernel hr (Q v) (p,q))
      (A/blockScale w*(2*N^(ξ/32)*edge (2*κ) w p q)) := by
  have hh : 0 < blockScale w := by unfold blockScale; positivity
  exact tail_bound hf hm (by positivity) (div_nonneg ha hh.le)
    (h.uniform (p,q)) (h.decay p q) (h.crude p q)

theorem TailKernel.pair (h : TailKernel W hr Q w A N M ξ C α) (hw : 0 < w)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (hf : TailWindow C α ξ κ N) (p q : UnitTorus) (S : Set UnitTorus) :
    Bound (Twin.law μ₀ (rawInfo W S).le) 4
      (fun v => physicalHeatSmoothedKernel hr (Q v.1 - Q v.2) (p,q))
      (2*(A/blockScale w*(2*N^(ξ/32)*edge (2*κ) w p q))) := by
  have hh := Twin.difference (h.point hw hm ha hf p q) (by decide) (rawInfo W S).le
  simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right] at hh ⊢
  exact hh

theorem TailKernel.inside (h : TailKernel W hr Q w A N M ξ C α)
    (hf : TailWindow C α ξ κ N) (hR : 2*legLimit ξ N*w ≤ R)
    (hp : dist p₀ x ≤ R/8) (hq : dist q₀ p₀ ≤ R/12) (hw : 0 < w) (ha : 0 ≤ A) :
    Bound (Twin.law μ₀ (rawInfo W (Metric.closedBall x (R/4))).le) 4
      (fun v => physicalHeatSmoothedKernel hr (Q v.1 - Q v.2) (p₀,q₀))
      (2*(A/blockScale w*localTail κ w (R/2))) := by
  have hr' : legLimit ξ N*w ≤ R/2 := by linarith only [hR]
  have hu := h.localize p₀ (R/2) hr' p₀ q₀ (by simpa using hw.le) (by linarith only [hq])
  have hs : Metric.closedBall p₀ (R/2/4) ⊆ Metric.closedBall x (R/4) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    linarith only [hz,hp,dist_triangle z p₀ x]
  have hg := hf.distant ((le_div_iff₀ hw).mpr hr')
  have hb : 0 < blockScale w := by unfold blockScale; positivity
  have hv := hu.mono (mul_le_mul_of_nonneg_left (add_le_add hg (le_refl (w^8))) (div_nonneg ha hb.le))
  have hi := (h.uniform (p₀,q₀)).integral (by decide)
  simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right] at hv hi ⊢
  exact Twin.enlarge (rawInfo_mono hs) (rawInfo W _).le hv (by decide) hi

end Critical.LinearFlow.Meter
