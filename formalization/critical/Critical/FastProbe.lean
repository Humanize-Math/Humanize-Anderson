import Critical.FastSample

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

attribute [local instance] Critical.fourier_separable
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

local instance fastProbeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def ordinary (d : Modes.Sample Ω) (t : ℝ) (x : Coordinates.Kinetic) (k : I) (z : Ω) :=
  diagonal (torusOperatorMode 1 k) (refSum t x k) (reaction d t x z)

def moved (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic) (P : Ω → Op)
    (x : Coordinates.Kinetic) (z : Ω) :=
  transport (reaction d t x z) (screen t x-screen t a) (P z)

def tangentEntry (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic) (P : Ω → Op)
    (x : Coordinates.Kinetic) (k : I) (z : Ω) :=
  differential (torusOperatorMode 1 k) (refSum t x k) (moved d t a P x z)

def vector (d : Modes.Sample Ω) (t : ℝ) (x : Coordinates.Kinetic) (k : I) (z : Ω) :=
  displacement (torusOperatorMode 1 k) (refSum t x k) (reaction d t x z)

def markedVector (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic) (P : Ω → Op)
    (x : Coordinates.Kinetic) (k : I) (z : Ω) :=
  marked (torusOperatorMode 1 k) (refSum t x k) (moved d t a P x z)

def energy (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic) (s : ℝ) (k : I) (z : Ω) :=
  quadratic (connector t a s) (vector d t (line a s) k z) (vector d t (line a s) k z)

def markedEnergy (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic) (P : Ω → Op)
    (s : ℝ) (k : I) (z : Ω) :=
  quadratic (connector t a s) (markedVector d t a P (line a s) k z)
    (vector d t (line a s) k z) +
  quadratic (connector t a s) (vector d t (line a s) k z)
    (markedVector d t a P (line a s) k z)

def free (t : ℝ) (a : Coordinates.Kinetic) (s : ℝ) (k : I) := (refSum t (line a s) k)⁻¹

variable {P : Ω → Op}

theorem moved_self (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic) (P : Ω → Op) (z : Ω) :
    moved d t a P a z = P z := by simp [moved,transport]

theorem Secure.moved_symmetric {M' : ℝ} (h : Secure d t a M) (g : Secure d t x M')
    (hp : Symmetric (P z)) : Symmetric (moved d t a P x z) := by
  refine transport_symm (g.symmetric z) ?_ hp
  intro u v
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,
    screen_symmetric h.positive h.small,screen_symmetric g.positive g.small]

theorem Safe.ordinary_deriv (h : Safe d t a M) (hs : s ∈ Ioo (0:ℝ) 1) (k : I) (z : Ω) :
    HasDerivAt (fun u => ordinary d t (line a u) k z)
      (reference a (free t a) (fun u => ordinary d t (line a u)) (energy d t a) s k z) s := by
  have ht := h.origin.positive
  have ha := h.origin.small
  have hv := Ioo_subset_Icc_self hs
  exact diagonal_deriv (refSum_deriv ht ha hv k) (refSum_pos ht (line_norm ha hv) k).ne'
    (response_deriv (h.along z hs) (screen_deriv ht ha hs))
    ((h s hv).symmetric z) (connector_symmetric ht ha hv) (connector_mode ht ha hv k)
    ((torusOperatorMode_orthonormal 1).norm_eq_one k)

set_option maxHeartbeats 930000 in
theorem Safe.tangent_deriv (h : Safe d t a M) (hp : Symmetric (P z))
    (hs : s ∈ Ioo (0:ℝ) 1) (k : I) :
    HasDerivAt (fun u => tangentEntry d t a P (line a u) k z)
      (remainder a (free t a) (fun u => tangentEntry d t a P (line a u))
        (markedEnergy d t a P) s k z) s := by
  have ht := h.origin.positive
  have ha := h.origin.small
  have hv := Ioo_subset_Icc_self hs
  unfold remainder markedEnergy markedVector vector tangentEntry free
  exact differential_deriv (R := fun u => reaction d t (line a u) z)
    (P := fun u => moved d t a P (line a u) z) (e := torusOperatorMode 1 k)
    (p := fun u => refSum t (line a u) k) (refSum_deriv ht ha hv k) (refSum_pos ht (line_norm ha hv) k).ne'
    (transport_deriv (R := fun u => reaction d t (line a u) z)
      (L := fun u => screen t (line a u)) (h.along z hs) (screen_deriv ht ha hs) (screen t a) (P z))
    ((h s hv).symmetric z) (h.origin.moved_symmetric (h s hv) hp)
    (connector_symmetric ht ha hv) (connector_mode ht ha hv k)

end Critical.LinearFlow.Meter

