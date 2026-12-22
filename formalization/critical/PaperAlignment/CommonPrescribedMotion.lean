import PaperAlignment.CommonPrescribedJet
import PaperAlignment.CommonPrescribedEnergy

noncomputable section
namespace Critical.Shield.Prescribed
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open RealAxis.HeatSymbol Method.Vary
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

namespace Exposure

variable {Z : Type} [MeasurableSpace Z] {s δ σ : ℝ} {Gₐ : KineticMatrix}
  {hₐ : matrixCube Gₐ (1/8)} (a : Exposure Z hₐ s δ) (z : Z)
local notation "a₀" => matrixHeat Gₐ hₐ

private theorem graph_bound (v : State) (f : UnitTorusL2) :
    ‖kineticJet v (a.liftR z f)‖ ≤
      (4*‖kinetic v‖ * (2*(1+(‖a.bare.V z‖+‖(a₀).L s‖)*‖a.resolved z‖))) * ‖f‖ := by
  let u := a.liftR z f
  let L := (a₀).L s
  have hh : ‖torusFreeGenerator 1 u‖ ≤ 2*‖a.bare.ref.D u‖ := by
    have hu := norm_sub_norm_le (torusFreeGenerator 1 u) (a.bare.ref.D u)
    rw [norm_sub_rev] at hu
    linarith only [hu,a.bare.ref.near u]
  have he : a.bare.ref.D u = f - (a.bare.V z (a.resolved z f) + L (a.resolved z f)) := by
    have he : (a₀).screened s (a.bare.A z) u = f := (a.inverse z).apply_inverse f
    rw [RealAxis.HeatSymbol.screened_apply,Sample.apply,add_assoc] at he
    exact eq_sub_of_add_eq he
  have hq : ‖a.bare.ref.D u‖ ≤ ‖f‖+(‖a.bare.V z‖+‖L‖)*(‖a.resolved z‖*‖f‖) := by
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (((a.bare.V z).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((a.resolved z).le_opNorm _)
        (norm_nonneg _))) ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((a.resolved z).le_opNorm _) (norm_nonneg _))))
  refine (kineticJet_bound v u).trans ((mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left hq (by norm_num))) (by positivity)).trans_eq ?_)
  unfold L
  ring

theorem insertion_bound (v : State) :
    ‖a.insertion z v‖ ≤ 8*‖kinetic v‖ * (1+(1+time s*‖a.bare.V z‖)/δ) := by
  have ht := time_pos s
  have hδ := a.pos
  have hc : ‖(a₀).L s‖ ≤ (time s)⁻¹ := by
    unfold RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro f
  rw [a.insertion_apply]
  refine (graph_bound a z v f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← mul_assoc _ 2,show 4*‖kinetic v‖ * 2 = 8*‖kinetic v‖ by ring]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  refine (mul_le_mul (add_le_add le_rfl hc) (a.bound z) (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem motion_bound (v : State) (D : Operator) :
    ‖a.motion z v D‖ / time s ≤
      (8*‖kinetic v‖ * (1+(1+time s*‖a.bare.V z‖)/δ) + ‖D‖*time s/δ)/δ := by
  have ht := time_pos s
  have hδ := a.pos
  rw [motion,norm_neg,div_le_iff₀ ht]
  refine (norm_mul_le _ _).trans ((mul_le_mul (a.bound z) ((norm_add_le _ _).trans
    (add_le_add (a.insertion_bound z v) ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (a.bound z) (norm_nonneg _))))) (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

end Exposure

variable {β : ℝ} {L B N c : ℝ} {i : Cutoff}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
  {G Gₐ : KineticMatrix} (hG : matrixCube G (1/8)) (hₐ : matrixCube Gₐ (1/8))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i))
  (fit : Fits q.setup N ⌊i.length⌋₊ m.width.B)
  (start : Start φ (Seed.copy W 0) q.setup L B N i)
  (hp : Principal (matrixKinetic G hG)) (hm : |c-1| ≤ L/i.ε^2)
  (hnear : ∀ j k, |G j k - Gₐ j k| ≤ ((⌊i.length⌋₊:ℝ)^4)⁻¹)
  (hb : 32*((⌊i.length⌋₊:ℝ)^4)⁻¹ ≤ 10*q.setup.δ/8)

/-- The order-two source carries a single power of the squared
radius ratio. The second term is the motion of the bounded potential. -/
theorem physical_motion (x : ℝ) {j : ℕ} (hj : j ≤ r.k) {y : ℝ} (hy : y ∈ r.arc j)
    (z : Space Ω) (v : State) (D : UnitTorusOperator) :
    let p := exposed W φ m hG hₐ hn r fit start hp hm hnear hb x hj hy
    let d := 10*q.setup.δ
    ‖p.motion z v D‖ / time (-y) ≤
      (8*‖kinetic v‖ * (1+(1+energyPrice q L B * (Real.exp y/i.ε)^2)/d) +
        ‖D‖*time (-y)/d)/d := by
  intro p d
  have hd : 0 < d := p.pos
  have hv : ‖p.bare.V z‖ ≤ energyPrice q L B / i.ε^2 :=
    (physical_bound W φ m hG hₐ hn r fit start hp hm x z j hj).trans
      (micro_price q start.hl start.hb i)
  have he : time (-y) * ‖p.bare.V z‖ ≤ energyPrice q L B * (Real.exp y/i.ε)^2 := by
    refine (mul_le_mul_of_nonneg_left hv (time_pos _).le).trans_eq ?_
    rw [time,neg_neg,div_pow];ring
  refine (p.motion_bound z v D).trans ?_
  change (8*‖kinetic v‖ * (1+(1+time (-y)*‖p.bare.V z‖)/d) + ‖D‖*time (-y)/d)/d ≤ _
  gcongr

#print axioms physical_motion
end Critical.Shield.Prescribed
