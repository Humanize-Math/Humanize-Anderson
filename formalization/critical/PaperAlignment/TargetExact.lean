import PaperAlignment.MassPhysical
import PaperAlignment.TargetCap



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetExactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {F : ℝ → State → ℝ} {a d : ℝ}

def MassChoice (v : Gauge W φ m B L) (R : ℝ) (x : State) (a d : ℝ) : Prop :=
  v.Capped R (d,x.2) ∧ v.lastHeight (d,x.2) = a

def TargetRange (R θ : ℝ) (x : State) (a : ℝ) : Prop :=
  |a| ≤ θ*R*x.2.1^2

theorem TargetRange.interior (h : TargetRange R θ x a)
    (ht : θ < 1) (hr : 0 < R) (hx : CouplingMatrix β L x) :
    |a| < R*x.2.1^2 :=
  lt_of_le_of_lt h (mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left hr ht) (sq_pos_of_pos hx.1))

theorem JointMassMap.exact_choice (h : v.JointMassMap J R E F)
    (ht : θ < 1) (hr : 0 < R) (hx : CouplingMatrix β L x) (hb : β ≤ 1) (hl : 65536 ≤ L)
    (he : 2*(φ.radius+3) < Real.exp L) (hj : massPrice φ B R < J)
    (ha : 5*R ≤ A) (hS : S/10 < (1-θ)*R)
    (hd : ∀ x : State, Trajectory.Body.Safe β J L x → RadialBound (v.sample x) P S A)
    (hu : TargetRange R θ x a) :
    v.MassChoice R x a (actualMass F a x) ∧
    ∀ d : ℝ, v.MassChoice R x a d → d = actualMass F a x := by
  obtain ⟨hp,hh⟩ := h.actual_target hx (hu.interior ht hr hx)
  have hy : |a/x.2.1^2| ≤ θ*R := by
    have hg := sq_pos_of_pos hx.1
    rw [abs_div,abs_of_pos hg,div_le_iff₀ hg]
    exact hu
  have hc := shave_margin (hd _ hp.1) ha hp.2.1 hy hS
  refine ⟨⟨⟨hp.1.mass,hc⟩,hh⟩,?_⟩
  intro d h'
  have hx' : CouplingMatrix β L (d,x.2) := hx
  obtain ⟨hs,hi⟩ := h'.1.interior hr hx' hb hl he hj ha hd
  rw [h'.2] at hi
  exact hp.2.2.2 d hs.toInside hi

theorem JointMassMap.cap_displacement (h : v.JointMassMap J R E F)
    (hr : 0 < R) (hx : CouplingMatrix β L x) (hb : β ≤ 1) (hl : 65536 ≤ L)
    (he : 2*(φ.radius+3) < Real.exp L) (hj : massPrice φ B R < J)
    (ha : 5*R ≤ A)
    (hd : ∀ x : State, Trajectory.Body.Safe β J L x → RadialBound (v.sample x) P S A)
    (hc : v.Capped R (a,x.2)) (hc' : v.Capped R (d,x.2)) :
    |a-d| ≤ 16*(2*Real.pi)^2*R*x.2.1^2*((Real.exp (-(β*L)))^2)⁻¹ := by
  have reduce (e) (hf : v.Capped R (e,x.2)) :
      let y := v.lastHeight (e,x.2)
      |y| < R*x.2.1^2 ∧ e = actualMass F y x := by
    obtain ⟨hs,hi⟩ := hf.interior hr (show CouplingMatrix β L (e,x.2) from hx) hb hl he hj ha hd
    have hy := hf.terminal hs.toInside
    exact ⟨hy,(h.actual_target hx hy).1.2.2.2 _ hs.toInside hi⟩
  obtain ⟨ha',ea⟩ := reduce a hc
  obtain ⟨hd',ed⟩ := reduce d hc'
  have hn : L ∈ Icc (⌊L⌋₊:ℝ) (⌊L⌋₊+1) :=
    ⟨Nat.floor_le v.pos.le,(Nat.lt_floor_add_one L).le⟩
  have hc := h.physical hx hx hn hd' ha'
  simp only [sub_self,norm_zero,abs_zero,zero_div,add_zero,mul_zero,zero_add] at hc
  rw [ea,ed]
  refine hc.trans ?_
  have h₀ := (abs_sub _ _).trans (add_le_add ha'.le hd'.le)
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀
    (by positivity : 0 ≤ 8*(2*Real.pi)^2)) (by positivity : 0 ≤ ((Real.exp (-(β*L)))^2)⁻¹)
    using 1
  ring

end Gauge
end Critical.Shield.Method.Vary
