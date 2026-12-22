import Critical.OriginTouchRoom
import Critical.OriginBeamRoom

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchTransportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchTransportTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

theorem beam_slow {r : ℝ} (h : Beam S₁ w B D κ) (hh : r ≤ κ) :
    Beam S₁ w B D r := by
  have hw := h.lower
  have hb := h.cost
  have ht {R : ℝ} (hr : D*w ≤ R) : toll w B κ R ≤ toll w B r R := by
    have hu := (mul_le_mul_of_nonneg_right h.radius hw.le).trans hr
    have hv : 0 ≤ R := by linarith only [hu,hw]
    unfold toll;gcongr
  refine ⟨hw,h.radius,hb,h.measurable,h.size,?_,?_⟩
  · intro x f hf u R hr
    obtain ⟨c,hi,hu,hc⟩ := h.cut hf u hr
    exact ⟨c,hi,hu,hc.trans (ht hr)⟩
  · intro x f hf R hr u v hm
    exact (h.change hf hr hm).trans (ht hr)

theorem rapid_slow {y : Contact Ω δ} (h : Rapid (y.a.shortGreen y.s) w C κ)
    (ht : y.S=w^2) (hw : 0 < w) (hc : 0 ≤ C) (hn : ‖normalized y‖ ≤ 1)
    (hr : 0 < r) (hh : r ≤ κ) :
    Rapid (y.a.shortGreen y.s) w (C+2) r := by
  intro x f hf R
  by_cases hu : 0 ≤ R
  · refine (h hf R).trans ?_
    gcongr;linarith
  have hv := (normalized y).le_of_opNorm_le hn f
  rw [normalized,ContinuousLinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg y.positive.le,inv_mul_le_iff₀ y.positive,ht,one_mul] at hv
  have he : 1 ≤ Real.exp (-(r*(R/w))) :=
    Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le
      (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu) hw.le)))
  refine (norm_sub_le _ _).trans ((add_le_add hv ((cut_norm _ _ _).trans hv)).trans ?_)
  rw [show w^2*‖f‖+w^2*‖f‖=w^2*2*1*‖f‖ by ring]
  gcongr;linarith
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance ovTouchTransportInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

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
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual TwoLoop.Return Charge

open Shot

variable {σ : ℝ}


theorem frame_actual {w₀ b c κ r : ℝ} (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (f : Frame (h.readTape hj hy) w₀ b c κ) (hk : r ≤ κ) :
    Frame (h.contact hj hy) w₀ b c r := by
  let a := h.readTape hj hy
  let b₀ := h.contact hj hy
  let T := m.restoredTape W φ h.data.i s.grid j
  have hv (z) : a.b.V (T z) = b₀.b.V z := (h.play_current j z).trans (h.potential j z)
  have he (z) : a.G (T z) = b₀.G z := by
    have ha : a.T (T z) = b₀.T z := by
      ext1 u
      rw [a.screened_add,b₀.screened_add,hv]
      rfl
    have hi := a.inverse (T z)
    rw [ha] at hi
    exact hi.unique (b₀.inverse z)
  refine ⟨f.lower,f.time,f.cost,f.price,?_,?_,?_⟩
  · intro z
    rw [← hv z]
    exact f.bound _
  · intro z
    rw [← hv z]
    exact f.travel _
  intro z x u hu R hr
  rw [← he z]
  have hw := f.lower
  have hc := f.price
  exact (f.rapid _ hu R hr).trans (by gcongr)
end Room
end Gauge
end Critical.Shield.Method.Vary
