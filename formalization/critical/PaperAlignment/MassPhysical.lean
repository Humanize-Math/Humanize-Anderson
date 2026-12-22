import PaperAlignment.JointMassMaps



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance massPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (secantPath p z c k i) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice
variable {θ S U V M : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}
variable {hb : β ≤ 1/100000000}

variable {K₀ C₀ : ℝ}

variable {ρ₀ : ℝ}


open scoped Interval
variable {n : ℕ} {E : ℝ}


theorem massRate_scale (v : Gauge W φ m B L) {x : State}
    (hi : Inside L x) :
    (Gauge.massRate β L)⁻¹ ≤ 8*(2*Real.pi)^2*x.2.1^2*((Real.exp (-(β*L)))^2)⁻¹ := by
  let p := record v.pos x
  have hp := v.pos
  have hv : L⁻¹ ≤ p.g^2 := by
    rw [inv_le_iff_one_le_mul₀ hp,mul_comm]
    have h₁ := one_le_pow₀ (n := 2) p.coupling_scale
    rwa [mul_pow,Real.sq_sqrt hp.le] at h₁
  unfold p at hv
  rw [(values v.pos x hi).2.1] at hv
  refine le_trans (b := 8*(2*Real.pi)^2*L⁻¹*((Real.exp (-(β*L)))^2)⁻¹) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity))
  unfold Gauge.massRate MassRay.price RealAxis.HeatSymbol.time
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  exact le_of_eq (by ring)

variable {F : ℝ → State → ℝ} {a d : ℝ}

def actualMass (F : ℝ → State → ℝ) (a : ℝ) (x : State) : ℝ := F (a/x.2.1^2) x

theorem JointMassMap.actual_target (h : v.JointMassMap J R E F)
    (hx : CouplingMatrix β L x) (ha : |a| < R*x.2.1^2) :
    let d := actualMass F a x
    v.PrescribedPoint J R (a/x.2.1^2) x d ∧ v.lastHeight (d,x.2) = a := by
  have hp := sq_pos_of_pos hx.1
  have hu : |a/x.2.1^2| < R := by rwa [abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  have hs := h.1 _ hu x hx
  exact ⟨hs,hs.2.2.1.trans (mul_div_cancel₀ _ hp.ne')⟩

theorem JointMassMap.physical (h : v.JointMassMap J R E F)
    (hp : CouplingMatrix β L p) (hz : CouplingMatrix β L z) (hn : L ∈ Icc (n:ℝ) (n+1))
    (ha : |a| < R*p.2.1^2) (hd : |d| < R*z.2.1^2) :
    |actualMass F d z - actualMass F a p| ≤
      (E/massWeight L)*(‖kinetic z-kinetic p‖ + |clock z-clock p|/(n:ℝ)) +
        8*(2*Real.pi)^2*(|d-a| + R*|p.2.1^2-z.2.1^2|)*((Real.exp (-(β*L)))^2)⁻¹ := by
  have hp' := sq_pos_of_pos hp.1
  have hz' := sq_pos_of_pos hz.1
  have hu : |a/p.2.1^2| < R := by rwa [abs_div,abs_of_pos hp',div_lt_iff₀ hp']
  have hv : |d/z.2.1^2| < R := by rwa [abs_div,abs_of_pos hz',div_lt_iff₀ hz']
  have hh := h.2 p z hp hz n hn _ _ hu hv
  have hr : (Gauge.massRate β L)⁻¹ ≤ 8*(2*Real.pi)^2*z.2.1^2*((Real.exp (-(β*L)))^2)⁻¹ :=
    massRate_scale v (x:=(F (d/z.2.1^2) z,z.2)) (h.1 _ hv z hz).1.toInside
  refine hh.trans (add_le_add le_rfl ?_)
  rw [div_eq_mul_inv _ (Gauge.massRate β L)]
  refine (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans ?_
  have hi : |d/z.2.1^2-a/p.2.1^2| * z.2.1^2 ≤ |d-a| + R*|p.2.1^2-z.2.1^2| := by
    conv_lhs => rhs; rw [← abs_of_pos hz']
    rw [← abs_mul]
    rw [show (d/z.2.1^2-a/p.2.1^2)*z.2.1^2 = (d-a)+(a/p.2.1^2)*(p.2.1^2-z.2.1^2)
      from by field_simp; ring]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hu.le (abs_nonneg _)
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ 8*(2*Real.pi)^2)) (by positivity : 0 ≤ ((Real.exp (-(β*L)))^2)⁻¹)
    using 1
  ring

#print axioms JointMassMap.physical
end Gauge
end Critical.Shield.Method.Vary
