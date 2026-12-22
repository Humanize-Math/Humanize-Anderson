import Critical.TangentThermalAperture
import Critical.TangentThermalCover

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovThermalOpeningInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovThermalOpeningTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus}



open scoped ComplexConjugate
open Room

open Shot Outer
namespace Optic
variable (p : s.Optic y j) (h : s.Room w)
local notation "c₀" => p.contact h
local notation "k₀" => j

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe (k₀)
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}


variable {ℓ t : ℝ}

theorem Onset.stretch_small (f : Onset N A θ y) (ht : 32 ≤ root N)
    (hc : Small (root N) g (stretch N A θ L)) (hl : A ≤ L) (hu : L ≤ A+1) :
    let ε := Real.exp (-L)
    let ℓ := Real.exp y / 2 / ε
    Small (root N/2) g ℓ ∧ root N / 2 / 2 ≤ ℓ := by
  intro ε r
  have he : 0 < ε := Real.exp_pos _
  have hx : 0 < root N := by linarith only [ht]
  obtain ⟨hl',hu'⟩ := f.fit.stretch_range hl hu
  have hr : root N/2/2 ≤ r := by
    refine (div_le_div_of_nonneg_right hl' (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    change (Tangent.Radii.radius N A θ 0 / ε)/2 ≤ Real.exp y/2/ε
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right f.left (by norm_num)) he.le
  refine ⟨⟨by linarith,by linarith only [hr,ht],?_,hc.positive,?_⟩,hr⟩
  · have hh : r ≤ (N^θ)^2*(Real.exp 1*root N)/2 := by
      unfold r
      refine (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right f.right (by norm_num)) he.le).trans ?_
      rw [div_right_comm,mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu' (sq_nonneg _))
        (by norm_num)
    exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right f.spread hx.le])
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (half_le_self hx.le) 30) hc.positive.le).trans hc.rate

theorem stretch_center (ht : Small t h.data.g ℓ)
    (hD : 1 ≤ R) (hx : (c₀).S/h.data.i.ε^2 ≤ t^4)
    (hJ : 2*|J| ≤ t) (hp : w ∈ Plate β J A) :
    (c₀).S*|w.2.1.1 - 1| ≤ R*(h.data.g*t^4) := by
  have hg := ht.positive
  have he := h.data.i.positive
  have hm : |w.2.1.1-1| ≤ 2*|J| * h.data.g^2/h.data.i.ε^2 := by
    rw [Room.data,(values h.pos w.2.1 h.inside).2.1,record_scale]
    exact hp.2.2.bound.le.trans (by gcongr; exact le_abs_self _)
  have hh : h.data.g*t^1 ≤ 1 := by
    simpa only [pow_zero,inv_one] using ht.reduce (by decide : 1+0 ≤ 30)
  rw [pow_one] at hh
  have hk : 2*|J| * h.data.g ≤ 1 :=
    (mul_le_mul_of_nonneg_right hJ hg.le).trans (by rw [mul_comm];exact hh)
  have hs := (c₀).positive
  calc
    _ ≤ (c₀).S*(2*|J| * h.data.g^2/h.data.i.ε^2) := mul_le_mul_of_nonneg_left hm hs.le
    _ = (2*|J| * h.data.g)*(h.data.g*((c₀).S/h.data.i.ε^2)) := by ring
    _ ≤ R*(h.data.g*t^4) := mul_le_mul (hk.trans hD)
      (mul_le_mul_of_nonneg_left hx hg.le) (by positivity) (zero_le_one.trans hD)

theorem flight_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (d₀ : JetSplit φ) :
    ∃ C R : ℝ, 1 ≤ C ∧ C ≤ R ∧ ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w) {y : ℝ} {j : ℕ} (p : s.Optic y j), Onset N A θ y → j < s.grid.k →
    w ∈ Plate β J A → h.Activation j (Real.exp (-β*A)) →
      p.Flight h d₀ C R (Real.exp y/2) (root N/2) ∧
        Small (root N) h.data.g (stretch N A θ (-w.1)) := by
  obtain ⟨C,hC,hc⟩ := Optic.zone_uniform W φ m B
  obtain ⟨R,hR,hr⟩ := source_limit (Seed.copy W 0) d₀ C
  obtain ⟨U,hU⟩ := eventually_atTop.mp (allowance_poly q.beta R 1)
  refine ⟨C,R,hC,hR,?_⟩
  filter_upwards [hc,eventually_ge_atTop U,eventually_ge_atTop (16416:ℝ),
    eventually_ge_atTop (2*(φ.radius+3+3)),grows.eventually (eventually_ge_atTop (4*|J|)),
    grows.eventually (eventually_ge_atTop (32:ℝ)),grows.eventually (eventually_ge_atTop
    (Real.exp 1))] with N h₁ hn hN hφ hJ h₅ h₆
  intro A θ s w h y j r f hi' hp ha
  have p := f.fit
  have hz := h₁ h r f hi' ha
  obtain ⟨hg,hg',hg''⟩ := h.plate_strength hp p
  have hL : h.data.i.length = -w.1 := h.data.size.length
  have hL₁ : 1 ≤ h.data.i.length := ((p.positive.le.trans p.low).trans hp.1).trans_eq hL.symm
  have hL₂ : 16416 ≤ Real.exp h.data.i.length := by
    linarith only [hN.trans p.low,hp.1,hL,Real.add_one_le_exp h.data.i.length]
  have hL₃ := Charge.point_clear d₀.up (by rw [d₀.radius];exact (hφ.trans p.low).trans hp.1) h.data
  rw [d₀.radius,add_assoc φ.radius 3 3,show (3:ℝ)+3=6 by norm_num] at hL₃
  obtain ⟨hL₀,hL'⟩ := Plate.limits hp s.pos.le
  let v := r.contact h
  let t := root N/2
  let σ := Real.exp y/2
  let ℓ := σ/Real.exp (-(-w.1))
  have hs : 0 < σ := by unfold σ; positivity
  have ht : v.S = σ^2 := r.size h
  have hi : Real.exp (-(A+2)) < h.data.i.ε := by
    rw [Room.data,record_scale,Real.exp_lt_exp]
    linarith only [hL']
  have hσ : (h.data.i.ε*ℓ)^2 = v.S := by
    rw [ht,show h.data.i.ε = _ from record_scale h.pos w.2.1]
    unfold ℓ
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hfull : Small (root N) h.data.g (stretch N A θ (-w.1)) :=
    Tangent.Origin.small p hL₀ hL' (by linarith only [h₅]) h₆ h.data.g_positive
      ((mul_le_mul_of_nonneg_left p.low (sq_nonneg _)).trans ((le_div_iff₀ s.pos).mp hg'))
  obtain ⟨hs₀,hℓ⟩ := f.stretch_small h₅ hfull hL₀ hL'
  refine ⟨?_,hfull⟩
  have he : v.S ≤ 1 := by
    have hm := h.observation_time r.bound r.arc
    exact (Aperture.half_size (h.contact r.bound r.arc)).le.trans
      (by linarith only [hm])
  obtain ⟨h₈,h₉⟩ := stretch_ratios h.data.i.positive hs₀ hℓ hσ
  obtain ⟨hg₁,hg₂,hg₃⟩ := stretch_rates hs₀ s.pos hg
  obtain ⟨hh,hj⟩ := hr (E := h.safe j) hL₁ hL₂ hL₃ hs₀.positive
    (hg''.trans (by norm_num)) he h₈ hz.regular (zero_lt_one.trans_le hs₀.unit) h₉
  have hf := hC.trans hR
  have h₀ : 1/A ≤ h.data.g := hg₃.trans
    (div_le_self h.data.g_positive.le (one_le_pow₀ hs₀.unit))
  refine ⟨hz,⟨hz.regular.relax hR,he,hs₀.positive,one_le_pow₀ hs₀.unit,hg₁,hh,
    fun x => ((hz.before x).1.less h₀),fun x => ((hz.before x).2.less h₀),
    r.initial_bound h (r.stretch_center h hs₀ hf h₈ (by linarith only [hJ]) hp)⟩,hj,ht,hi,
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := hfull.unit; positivity)
      (half_le_self (zero_le_one.trans hfull.unit)) 4) (zero_le_one.trans hf)).trans
        (stretch_weight p (zero_le_one.trans hf) ?_),hg₂,hs₀.unit,hg₃,p.positive.le.trans p.low⟩
  simpa only [pow_one] using hU A (hn.trans p.low)
end Optic
end Gauge
end Critical.Shield.Method.Vary



