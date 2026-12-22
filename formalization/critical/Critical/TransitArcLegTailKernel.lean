import Critical.TransitArcLegTailCosts

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegTailKernelSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

structure TailKernel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hr : 0 < r) (Q : (ℕ → Ω) → Op) (w A N M ξ C α : ℝ) : Prop where
  uniform : ∀ p : UnitTorus × UnitTorus,
    Bound μ₀ 4 (fun z => physicalHeatSmoothedKernel hr (Q z) p) (A/blockScale w*N^(ξ/64))
  decay : ∀ p q : UnitTorus,
    Bound μ₀ 4 (fun z => physicalHeatSmoothedKernel hr (Q z) (p,q))
      (A/blockScale w*(N^C*Real.exp (-α*(dist p q/w))+Real.exp (-M)))
  crude : ∀ p q : UnitTorus,
    Bound μ₀ 4 (fun z => physicalHeatSmoothedKernel hr (Q z) (p,q))
      (A/blockScale w*(Real.exp (C*M)*Real.exp (-α*(dist p q/w))))
  localize : ∀ x : UnitTorus, ∀ R : ℝ, legLimit ξ N*w ≤ R →
    ∀ p q : UnitTorus, dist p x ≤ w → dist q x ≤ R/6 →
      Bound (Twin.law μ₀ (rawInfo W (Metric.closedBall x (R/4))).le) 4
        (fun v => physicalHeatSmoothedKernel hr (Q v.1 - Q v.2) (p,q))
        (A/blockScale w*(N^C*Real.exp (-α*(R/w))+w^8))

theorem TailKernel.twins (h : TailKernel W hr Q w A N M ξ C α)
    (b : Seed.Cover w) (hw : 0 < w) (hm : 0 ≤ M) (ha : 0 ≤ A)
    (hf : TailWindow C α ξ κ N) :
    TwinTests W b hr Q (legLimit ξ N*A) (legLimit ξ N) κ := by
  have hb : 0 < blockScale w := by unfold blockScale; positivity
  have he := div_nonneg ha hb.le
  constructor
  · intro i j p q hp hq
    have hu := tail_bound hf hm (div_nonneg (dist_nonneg (x:=p) (y:=q)) hw.le) he
      (h.uniform (p,q)) (h.decay p q) (h.crude p q)
    have hd : dist (b.center i) (b.center j)/w ≤ dist p q/w+2 := by
      rw [div_le_iff₀ hw,add_mul,div_mul_cancel₀ _ hw.ne']
      linarith only [dist_triangle (b.center i) p (b.center j),dist_triangle p q (b.center j),
        dist_comm p (b.center i),hp,hq]
    exact hu.mono ((mul_le_mul_of_nonneg_left (hf.center hd) he).trans_eq (by unfold rowPrice; ring))
  intro i j R hR hd p q hp hq
  have hu : 24*w ≤ R := (mul_le_mul_of_nonneg_right hf.scale hw.le).trans hR
  have hx : dist q (b.center i) ≤ R/6 := by
    linarith only [dist_triangle q (b.center j) (b.center i),dist_comm (b.center i) (b.center j),
      hq,hu,hd]
  refine (h.localize _ R hR p q hp hx).mono ?_
  have h₀ : N^C*Real.exp (-α*(R/w))+w^8 ≤ localTail κ w R :=
    add_le_add (hf.distant ((le_div_iff₀ hw).mpr hR)) le_rfl
  refine (mul_le_mul_of_nonneg_left h₀ he).trans ?_
  have h₁ : 0 ≤ localTail κ w R := by unfold localTail; positivity
  refine (le_mul_of_one_le_left (mul_nonneg he h₁)
    (show 1 ≤ legLimit ξ N by linarith only [hf.scale])).trans_eq ?_
  ring

end Critical.LinearFlow.Meter
