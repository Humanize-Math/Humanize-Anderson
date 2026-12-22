import Critical.TransitArcLegTailKernel

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegTailPlainSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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


structure NearKernel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hr : 0 < r) (Q : (ℕ → Ω) → Op) (w A N ξ C α : ℝ) : Prop where
  uniform : ∀ p : UnitTorus × UnitTorus,
    Bound μ₀ 4 (fun z => physicalHeatSmoothedKernel hr (Q z) p) (A/blockScale w*N^(ξ/64))
  localize : ∀ x : UnitTorus, ∀ R : ℝ, legLimit ξ N*w ≤ R →
    ∀ p q : UnitTorus, dist p x ≤ w → dist q x ≤ R/6 →
      Bound (Twin.law μ₀ (rawInfo W (Metric.closedBall x (R/4))).le) 4
        (fun v => physicalHeatSmoothedKernel hr (Q v.1 - Q v.2) (p,q))
        (A/blockScale w*(N^C*Real.exp (-α*(R/w))+w^8))

theorem NearKernel.with_decay (h : NearKernel W hr Q w A N ξ C α)
    (hw : 0 < w) (ha : 0 ≤ A) (hn : 1 ≤ N) (hc : 1 ≤ C) (hm : N ≤ M)
    (hd : ∀ p q : UnitTorus, ∀ z, ‖physicalHeatSmoothedKernel hr (Q z) (p,q)‖ ≤
      A/blockScale w*(N*Real.exp (-α*(dist p q/w)))) :
    TailKernel W hr Q w A N M ξ C α := by
  have hp := zero_lt_one.trans_le hn
  have hu : N ≤ N^C := by simpa using Real.rpow_le_rpow_of_exponent_le hn hc
  have hv : N ≤ Real.exp (C*M) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [hm,le_mul_of_one_le_left (hp.le.trans hm) hc]
  have hb : 0 < blockScale w := by unfold blockScale; positivity
  have hh (p q : UnitTorus) :
      Bound μ₀ 4 (fun z => physicalHeatSmoothedKernel hr (Q z) (p,q))
        (A/blockScale w*(N*Real.exp (-α*(dist p q/w)))) := by
    let E := A/blockScale w*(N*Real.exp (-α*(dist p q/w)))
    have he : 0 ≤ E := by unfold E; positivity
    have hg : Bound μ₀ 4 (fun _ => E) E :=
      Bound.constant (show ‖E‖ ≤ E from (Real.norm_of_nonneg he).le)
    refine hg.major (h.uniform (p,q)).measured (.of_forall fun z => ?_)
    exact (hd p q z).trans_eq (Real.norm_of_nonneg he).symm
  refine ⟨h.uniform,fun p q => (hh p q).mono ?_,fun p q => (hh p q).mono ?_,h.localize⟩
  · exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le) (Real.exp_pos _).le) (by positivity)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le) (by positivity)

omit [StandardBorelSpace Ω] in
theorem tail_amplitude (hw : 0 < w) (ht : w^2 = t) (hn : 1 ≤ N) (hc : 4096*B ≤ Real.sqrt N) :
    B/t^2 ≤ t*(Real.sqrt N)⁻¹/blockScale w*N := by
  have he : blockScale w = 4096*t^3 := by rw [← ht,blockScale]; ring
  have hp := zero_lt_one.trans_le hn
  have h₀ : 0 < t := ht ▸ sq_pos_of_pos hw
  rw [he]
  have hh := Real.sqrt_pos.mpr hp
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have ha := mul_le_mul_of_nonneg_right hc hh.le
  rw [← sq,Real.sq_sqrt hp.le] at ha
  linarith only [mul_le_mul_of_nonneg_right ha (pow_nonneg h₀.le 3)]

end Critical.LinearFlow.Meter
