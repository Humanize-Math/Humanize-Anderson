import Critical.TransitArcLegOuterAcross

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMotionBaseSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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


variable {β δ ρ : ℝ} {a' a₀' : Coordinates.Kinetic}


structure BaseMotion (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hr : 0 < r) (Q : (ℕ → Ω) → Op) (w A N ξ C α : ℝ) : Prop where
  basic : SingleColumn W hr Q w A N ξ C α
  far : ∀ p q : UnitTorus, EntryPrice μ₀ hr Q p q (A/blockScale w*(N*edge (128*α) w p q))

theorem BaseMotion.distant (h : BaseMotion W hr Q w A N ξ C α)
    (p q : UnitTorus) (S : Set UnitTorus) :
    EntryPrice (Twin.law μ₀ (rawInfo W S).le) hr (twinGap Q) p q
      (2*(A/blockScale w*(N*edge (128*α) w p q))) := by
  have he := Twin.difference (h.far p q) (by decide) (rawInfo W S).le
  simp only [EntryPrice,twinGap,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right] at he ⊢
  exact he

theorem BaseMotion.across_pair (h : BaseMotion W hr Q w A N ξ C α)
    (e : OuterScale γ (128*α) α K ξ C N) (hw : 0 < w) (ha : 0 ≤ A)
    (hR : legLimit (ξ/2) N*w ≤ R) (hp : dist p₀ x ≤ w) (q : UnitTorus) :
    Across (Twin.law μ₀ (rawInfo W (Metric.closedBall x (R/4))).le) hr (twinGap Q) p₀ q w γ
      (2*(A/blockScale w*(N^C*Real.exp (-α*(R/w))+w^8)/N)) := by
  have hn := zero_lt_one.trans_le e.large
  have hb : 0 ≤ A/blockScale w := by unfold blockScale; positivity
  intro z l
  by_cases hu : dist z x ≤ R/8 ∧ dist l z ≤ R/12
  · have hh : 0 ≤ 2*(A/blockScale w*(N^C*Real.exp (-α*(R/w))+w^8)/N) := by positivity
    exact ⟨_,h.basic.inside e hw.le hR hu.1 hu.2,
      (e.contract hw p₀ z (mul_nonneg (Real.exp_pos _).le hh)).trans (e.contract hw q l hh)⟩
  refine ⟨_,h.distant z l _,?_⟩
  exact (mul_le_mul_of_nonneg_left (e.contract hw q l
    (by unfold Source.edge; positivity)) (Real.exp_pos _).le).trans (e.far_cost hw hR hp hu hb)

private theorem motion_edges (hw : 0 < w) (ha : 0 < β) (hg : β ≤ γ)
    (i j p q : UnitTorus) :
    edge γ w p i * (edge γ w q j * edge β w i j) ≤ edge β w p q := by
  unfold Source.edge
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  simp only [← mul_div_assoc,← add_div]
  rw [div_le_div_iff_of_pos_right hw]
  have h : dist p q ≤ dist p i + dist i j + dist q j := by
    linarith only [dist_triangle p i j,dist_triangle p j q,dist_comm j q]
  linarith only [mul_le_mul_of_nonneg_left h ha.le,
    mul_le_mul_of_nonneg_right hg (dist_nonneg (x:=p) (y:=i)),
    mul_le_mul_of_nonneg_right hg (dist_nonneg (x:=q) (y:=j))]

theorem BaseMotion.across_far (h : BaseMotion W hr Q w A N ξ C α)
    (hw : 0 < w) (ha : 0 ≤ A) (hn : 0 ≤ N) (hh : 0 < α) (hg : 128*α ≤ γ)
    (p q : UnitTorus) :
    Across μ₀ hr Q p q w γ (A/blockScale w*(N*edge (128*α) w p q)) := by
  intro i j
  refine ⟨_,h.far i j,?_⟩
  have he := mul_le_mul_of_nonneg_left (motion_edges hw (by positivity) hg i j p q)
    (show 0 ≤ A/blockScale w*N by unfold blockScale; positivity)
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))

end Critical.LinearFlow.Meter
