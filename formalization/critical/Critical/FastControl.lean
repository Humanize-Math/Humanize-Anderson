import Critical.FastRows
import Critical.MeterInverse

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastrowsMeterInverseSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open scoped NNReal
open Shield.VaryMatrix
variable {b : ℝ → Modes.Sample Ω} {J C r u : ℝ}

/-- The constants here are permitted to depend on the ultraviolet cutoff.
Only the anchor and projected moment bounds will be uniform. -/
structure Regular (b : ℝ → Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (M J C : ℝ) : Prop where
  safe : ∀ u ∈ Icc (0:ℝ) 1, Safe (b u) t a M
  nonneg : 0 ≤ J
  rate : 0 ≤ C
  bound : ∀ u ∈ Icc (0:ℝ) 1, ∀ z, ‖(b u).V z‖ ≤ J
  compare : ∀ r ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
    (∀ z, ‖(b r).V z-(b u).V z‖ ≤ C*dist r u) ∧
    ∃ (G H : Modes.KineticMatrix) (hG : Modes.matrixCube G (1/8)) (hH : Modes.matrixCube H (1/8)),
      (b r).ref.D = (Modes.matrixKinetic G hG).D ∧
      (b u).ref.D = (Modes.matrixKinetic H hH).D ∧
      ∀ i j, |G i j - H i j| ≤ C*dist r u

namespace Regular
variable (h : Regular b t a M J C)

def radius (M J C : ℝ) := (8*(1+J*M)+M)*C

include h in
theorem residual (hr : r ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) (z : Ω) (f : E₀) :
    ∃ w : E₀, ‖w‖ ≤ radius M J C * dist r u * ‖f‖ ∧
      reaction (b u) t (line a s) z f - reaction (b r) t (line a s) z f =
        reaction (b r) t (line a s) z w := by
  obtain ⟨hv,G,H,hG,hH,hD,hE,hm⟩ := h.compare _ hr _ hu
  let d := b r
  let e := b u
  let R := reaction d t (line a s) z
  let S := reaction e t (line a s) z
  have hd := h.safe _ hr s hs
  have he := h.safe _ hu s hs
  have hM := he.amount
  have hJ := h.nonneg
  have hC := h.rate
  let L := screen t (line a s)
  let v : UnitTorusDomain := ⟨S f,(he.solve z).1.inDomain f⟩
  let y := Modes.matrixHeat _ (Trajectory.Body.cube (0,0,line a s) he.small)
  let p := -Real.log (Real.sqrt t)
  have heq : L = y.L p := screen_eq he.positive he.small
  have H₀ : e.ref.D v + (e.V z (S f) + L (S f)) = f := by
    rw [← add_assoc]
    exact (he.solve z).1.apply_inverse f
  have hS : ‖S f‖ ≤ M*‖f‖ := (S.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (he.solve z).2 (norm_nonneg _))
  have hs₁ : y.screened p (Modes.matrixKinetic H hH).D v = f - e.V z (S f) := by
    rw [RealAxis.HeatSymbol.screened_apply,← hE,← heq]
    apply eq_sub_of_add_eq
    rw [add_right_comm,add_assoc]
    exact H₀
  have hs₂ : ‖y.screened p (Modes.matrixKinetic H hH).D v‖ ≤ (1+J*M)*‖f‖ := by
    rw [hs₁,add_mul,one_mul,mul_assoc]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (((e.V z).le_opNorm _).trans
      (mul_le_mul (h.bound u hu z) hS (norm_nonneg _) hJ)))
  let w := addBounded (d.A z) L v - f
  have hw : w = (y.screened p (Modes.matrixKinetic G hG).D v -
      y.screened p (Modes.matrixKinetic H hH).D v) + (d.V z - e.V z) (S f) := by
    rw [hs₁,RealAxis.HeatSymbol.screened_apply,← heq,← hD,ContinuousLinearMap.sub_apply]
    change d.ref.D v + d.V z (S f) + L (S f) - f =
      d.ref.D v + L (S f) - (f-e.V z (S f)) + (d.V z (S f)-e.V z (S f))
    abel
  refine ⟨w,?_,?_⟩
  · rw [hw]
    have hn := mul_nonneg hC (dist_nonneg (x := r) (y := u))
    exact (norm_add_le _ _).trans ((add_le_add
      ((screened_change hG hH hn hm p (Or.inl (rfl : y = y)) v).trans
        (mul_le_mul_of_nonneg_left hs₂ (by positivity)))
      (((d.V z-e.V z).le_opNorm _).trans (mul_le_mul (hv z) hS (norm_nonneg _) hn))).trans_eq
      (by unfold radius; ring))
  change S f - R f = R (addBounded (d.A z) L v - f)
  rw [map_sub]
  exact congrArg (· - R f) ((hd.solve z).1.inverse_apply v).symm

include h in
theorem track : ∃ K : ℝ≥0, Track b t a M K := by
  have hM := (h.safe 0 (left_mem_Icc.mpr zero_le_one)).origin.amount
  have hJ := h.nonneg
  have hC := h.rate
  refine ⟨⟨M * radius M J C,by unfold radius; positivity⟩,h.safe,fun s hs z =>
    LipschitzOnWith.of_dist_le_mul fun u hu r hr => ?_⟩
  rw [dist_eq_norm,dist_comm u r]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  obtain ⟨w,hw,he⟩ := h.residual hr hu hs z f
  rw [ContinuousLinearMap.sub_apply,he]
  exact ((reaction _ _ _ _).le_opNorm _).trans
    ((mul_le_mul ((h.safe _ hr _ hs).solve z).2 hw (norm_nonneg _) hM.le).trans_eq
      (by change _ = (M*radius M J C)*dist r u*‖f‖; ring))

end Regular
end Critical.LinearFlow.Meter

