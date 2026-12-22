import Critical.FastSample
import Critical.AlarmTransportMoment

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastMomentsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
structure OpMoment (X : ℝ → Ω → Op) where
  bound : ℝ
  nonneg : 0 ≤ bound
  size : ∀ s ∈ Icc (0:ℝ) 1, ∀ z, ‖X s z‖ ≤ bound
  meas : ∀ s ∈ Icc (0:ℝ) 1, ∀ f, Measurable (fun z => X s z f)
  cont : ∀ z, ContinuousOn (fun s => X s z) (Icc 0 1)

namespace OpMoment
variable {X Y : ℝ → Ω → Op} (h : OpMoment X) (g : OpMoment Y)

def mul : OpMoment (fun s z => X s z * Y s z) where
  bound := h.bound*g.bound
  nonneg := mul_nonneg h.nonneg g.nonneg
  size _ hs z := (norm_mul_le _ _).trans
    (mul_le_mul (h.size _ hs z) (g.size _ hs z) (norm_nonneg _) h.nonneg)
  meas _ hs f := measurable_operator_apply_random _ (h.meas _ hs) (g.meas _ hs f)
  cont z := (h.cont z).mul (g.cont z)

def sub : OpMoment (fun s z => X s z - Y s z) where
  bound := h.bound+g.bound
  nonneg := add_nonneg h.nonneg g.nonneg
  size _ hs z := (norm_sub_le _ _).trans (add_le_add (h.size _ hs z) (g.size _ hs z))
  meas _ hs f := (h.meas _ hs f).sub (g.meas _ hs f)
  cont z := (h.cont z).sub (g.cont z)

def fixed {F : ℝ → Op} (hF : ContinuousOn F (Icc 0 1)) :
    OpMoment (Ω := Ω) (fun s _ => F s) where
  bound := max 0 (isCompact_Icc.exists_bound_of_continuousOn hF).choose
  nonneg := le_max_left _ _
  size _ hs _ := ((isCompact_Icc.exists_bound_of_continuousOn hF).choose_spec _ hs).trans
    (le_max_right _ _)
  meas _ _ _ := measurable_const
  cont _ := hF

def act {f : ℝ → Ω → E₀} (v : VectorMoment 0 1 f) :
    VectorMoment 0 1 (fun s z => X s z (f s z)) where
  bound := h.bound*v.bound
  nonneg := mul_nonneg h.nonneg v.nonneg
  size s hs z := ((X s z).le_opNorm _).trans
    (mul_le_mul (h.size _ hs z) (v.size _ hs z) (norm_nonneg _) h.nonneg)
  meas _ hs := measurable_operator_apply_random _ (h.meas _ hs) (v.meas _ hs)
  cont z := (h.cont z).clm_apply (v.cont z)

end OpMoment

namespace Envelope
variable {F H : ℝ → Ω → ℝ} {Y Z : ℝ → Ω → E₀}

def fixed {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 1)) :
    Moment 0 1 (fun s (_ : Ω) => f s) where
  bound := max 0 (isCompact_Icc.exists_bound_of_continuousOn h).choose
  nonneg := le_max_left _ _
  size _ hs _ := (Real.norm_eq_abs _).symm.trans_le
    (((isCompact_Icc.exists_bound_of_continuousOn h).choose_spec _ hs).trans (le_max_right _ _))
  meas _ _ := measurable_const
  cont _ := h

def add (h : Moment 0 1 F) (g : Moment 0 1 H) : Moment 0 1 (fun s z => F s z+H s z) where
  bound := h.bound+g.bound
  nonneg := add_nonneg h.nonneg g.nonneg
  size _ hs z := (abs_add_le _ _).trans (add_le_add (h.size _ hs z) (g.size _ hs z))
  meas _ hs := (h.meas _ hs).add (g.meas _ hs)
  cont z := (h.cont z).add (g.cont z)

def sub (h : Moment 0 1 F) (g : Moment 0 1 H) : Moment 0 1 (fun s z => F s z-H s z) where
  bound := h.bound+g.bound
  nonneg := add_nonneg h.nonneg g.nonneg
  size _ hs z := (abs_sub _ _).trans (add_le_add (h.size _ hs z) (g.size _ hs z))
  meas _ hs := (h.meas _ hs).sub (g.meas _ hs)
  cont z := (h.cont z).sub (g.cont z)

def const (u : E₀) : VectorMoment 0 1 (fun _ (_ : Ω) => u) where
  bound := ‖u‖
  nonneg := norm_nonneg _
  size _ _ _ := le_rfl
  meas _ _ := measurable_const
  cont _ := continuousOn_const

def scalar (h : VectorMoment 0 1 Y) (g : VectorMoment 0 1 Z) :
    Moment 0 1 (fun s z => (⟪Y s z,Z s z⟫_ℂ).re) where
  bound := h.bound*g.bound
  nonneg := mul_nonneg h.nonneg g.nonneg
  size _ hs z := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul (h.size _ hs z) (g.size _ hs z) (norm_nonneg _) h.nonneg))
  meas _ hs := Complex.continuous_re.measurable.comp
    ((continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp
      ((h.meas _ hs).prodMk (g.meas _ hs)))
  cont z := Complex.continuous_re.comp_continuousOn
    ((h.cont z).inner (𝕜 := ℂ) (g.cont z))

def vecSub (h : VectorMoment 0 1 Y) (g : VectorMoment 0 1 Z) :
    VectorMoment 0 1 (fun s z => Y s z-Z s z) where
  bound := h.bound+g.bound
  nonneg := add_nonneg h.nonneg g.nonneg
  size _ hs z := (norm_sub_le _ _).trans (add_le_add (h.size _ hs z) (g.size _ hs z))
  meas _ hs := (h.meas _ hs).sub (g.meas _ hs)
  cont z := (h.cont z).sub (g.cont z)

end Envelope
end Critical.LinearFlow.Meter

