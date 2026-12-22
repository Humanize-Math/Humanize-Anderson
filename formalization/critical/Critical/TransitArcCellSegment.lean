import Critical.TransitArcCellBlend
import Critical.TransitArcCellForce
import Critical.TransitArcCellRapid
import Critical.SeedPrincipal

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcCellSegmentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcCellSegmentSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


structure ShortBase (d : Modes.Sample Ω) (G : KineticMatrix) (t : ℝ) : Prop where
  cube : matrixCube G (1/8)
  narrow : matrixCube G (1/32)
  kinetic : d.ref.D = (matrixKinetic G cube).D
  clip : ∀ z, t*‖d.V z‖ ≤ 1/8
  localOp : ∀ z ψ u, d.V z (Decay.weight ψ u) = Decay.weight ψ (d.V z u)

structure ShortRate (Ω : Type) [MeasurableSpace Ω] (w t C κ : ℝ) : Prop where
  positive : 0 < w
  time : 0 < t
  small : t ≤ w^2
  cost : 0 ≤ C
  decay : 0 < κ
  rate : ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      {d : Modes.Sample Ω} {a : Coordinates.Kinetic} (z : Ω),
      d.ref.D = (matrixKinetic G hG).D → Prepared (d.V z) w 0 →
      Secure d t a (t/(1/4)) → Rapid (reaction d t a z) w C κ

theorem short_rates (Ω : Type) [MeasurableSpace Ω] :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ {w t : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      0 < t → t ≤ w^2 → ShortRate Ω w t C κ := by
  obtain ⟨C,κ,hC,hκ,h⟩ := rapid_mixed (Ω:=Ω) (by norm_num : (0:ℝ) < 1/4)
  exact ⟨C,κ,hC,hκ,fun {_ _} hw hu hπ ht hs =>
    ⟨hw,ht,hs,hC,hκ,h hw hu hπ hs⟩⟩

theorem ShortBase.secure (hd : ShortBase d G t) (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) :
    Secure d t a (t/(1/4)) :=
  cell_secure ht ha hd.cube (fun i j => (hd.narrow i j).trans (by norm_num))
    hd.kinetic (fun z => (hd.clip z).trans (by norm_num))

theorem ShortBase.rapid (hd : ShortBase d G t) (hh : ShortRate Ω w t C κ)
    (ha : ‖a‖ ≤ 1/8) (z : Ω) : Rapid (reaction d t a z) w C κ := by
  intro x f hf
  exact hh.rate hd.cube z hd.kinetic (Prepared.locality (hd.localOp z))
    (hd.secure hh.time ha) hf

def stepLimit (B : ℝ) := min (1/64) (1/(8*(B+1)))

theorem stepLimit_pos (hb : 0 ≤ B) : 0 < stepLimit B := by unfold stepLimit; positivity

theorem ShortBase.perturbed (hd : ShortBase d G t) (he : ShortBase e G' t)
    (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hb : 0 ≤ B)
    (hv : ∀ z, t*(|r| * ‖e.V z-d.V z‖) ≤ B)
    (hh : 0 < h) (hh' : h ≤ stepLimit B)
    (hp : matrixCube (blend G G' (h*r)) (1/8))
    (hp' : matrixCube (blend G G' (h*r)) (1/16)) :
    Secure (combined d e (h*r) hp) t a (t/(1/4)) ∧
    ∀ z, Prepared ((combined d e (h*r) hp).V z) w 0 := by
  constructor
  · refine cell_secure ht ha hp hp' rfl ?_
    intro z
    have hg := (le_div_iff₀ (by positivity : 0 < 8*(B+1))).mp
      (hh'.trans (min_le_right _ _))
    let V := e.V z-d.V z
    change t*‖d.V z + ((h*r:ℝ):ℂ) • V‖ ≤ _
    have hs : ‖((h*r:ℝ):ℂ) • V‖ ≤ h*(|r| * ‖V‖) := by
      refine (norm_smul_le ((h*r:ℝ):ℂ) V).trans_eq ?_
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hh,mul_assoc]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add le_rfl hs)) ht.le).trans ?_
    rw [mul_add,mul_left_comm t h]
    exact (add_le_add (hd.clip z) (mul_le_mul_of_nonneg_left (hv z) hh.le)).trans
      (by linarith only [hg,hh])
  intro z
  apply Prepared.locality
  intro ψ u
  simp only [combined,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,map_add,map_smul,map_sub,hd.localOp,he.localOp]

end Critical.LinearFlow.Meter
