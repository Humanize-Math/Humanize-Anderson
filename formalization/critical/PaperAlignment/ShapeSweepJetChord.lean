import Critical.TransitFreezeRegular
import PaperAlignment.ShapeChordFace
import PaperAlignment.ShapeChordSpan

/-! First-order heat and kinetic changes along a fixed direction, at a moving
base point. Only the potential component depends on the interpolated noise. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetChord : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

theorem joint_dist (h : (F.pinned r₀).Room w) (g : (F.pinned r₁).Room u) (i j : Fin 4) :
    |h.data.G i j - g.data.G i j| ≤ dist w u := by
  rw [Room.data,Room.data,(values _ _ h.inside).2.2,(values _ _ g.inside).2.2,
    G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
  have hc := norm_le_pi_norm (w.2.1.2.2-u.2.1.2.2) (index i j)
  rw [← dist_eq_norm] at hc
  have hd : dist w.2.1 u.2.1 ≤ dist w u := by
    conv_rhs => rw [Prod.dist_eq,Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  refine hc.trans (le_trans ?_ hd)
  conv_rhs => rw [Prod.dist_eq,Prod.dist_eq]
  exact (le_max_right _ _).trans (le_max_right _ _)

variable (h : (F.pinned r₀).Room w)

private theorem principal_tendsto (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (ht : Tendsto a atTop (𝓝 w)) (j : ℕ) :
    Tendsto (fun n => Lens.principal ((ha n).stage j).ref) atTop
      (𝓝 (Lens.principal (h.stage j).ref)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hd : Tendsto (fun n => 4*dist (a n) w) atTop (𝓝 0) := by
    simpa using (ht.dist (tendsto_const_nhds (x := w))).const_mul (4:ℝ)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hd
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro f
  rw [ContinuousLinearMap.sub_apply,Lens.principal_apply,Lens.principal_apply,
    (ha n).kinetic_stage,h.kinetic_stage]
  exact (matrixKinetic_change (ha n).cube h.cube dist_nonneg
    (joint_dist (ha n) h) (Lens.lift f)).trans_eq (by rw [Lens.lift_repr])

private theorem heat_tendsto (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (ht : Tendsto a atTop (𝓝 w)) (t : ℝ) :
    Tendsto (fun n => (matrixHeat (ha n).data.G (ha n).cube).halfHeat t) atTop
      (𝓝 ((matrixHeat h.data.G h.cube).halfHeat t)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hd : Tendsto (fun n => 8*dist (a n) w) atTop (𝓝 0) := by
    simpa using (ht.dist (tendsto_const_nhds (x := w))).const_mul (8:ℝ)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    Lens.heat_change (ha n).cube h.cube dist_nonneg (joint_dist (ha n) h) t) hd

private theorem affine (g : (F.pinned r₀).Room u) {ε : ℝ} (g' : (F.pinned r₁).Room (u+ε • v)) (k : Grid 4) :
    matrixSymbol g'.data.G k - matrixSymbol g.data.G k =
      ε*(matrixSymbol (G v.2.1) k - matrixSymbol 1 k) := by
  rw [Room.data,Room.data,(values _ _ g'.inside).2.2,(values _ _ g.inside).2.2]
  simp only [matrixSymbol,add_sub_add_left_eq_sub,matrixForm,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [G,Matrix.of_apply,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem kinetic_shift {v : Input} {θ : ℝ} (h : (F.pinned r₀).Room w) (g : (F.pinned r₁).Room (w+θ • v))
    (j : ℕ) (f : UnitTorusDomain) :
    (g.stage j).ref.D f - (h.stage j).ref.D f = (θ:ℂ) • kineticJet v.2.1 f := by
  rw [g.kinetic_stage,h.kinetic_stage]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_sub,map_smul,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,
    matrixKinetic_repr,matrixKinetic_repr,kineticJet_repr,← sub_mul,smul_eq_mul,
    ← mul_assoc,← Complex.ofReal_sub,← Complex.ofReal_mul]
  congr 2
  exact affine h g k

theorem joint_triple_chord {y : ℝ} (hj : j ≤ F.grid.k) (hy : y ∈ F.grid.arc j) (z : ℕ → Ω)
    (ha : ∀ n, (F.pinned (rₐ n)).Room (b n+θ n • v)) (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (ch : Chord θ (fun n => b n+θ n • v) b w v) {D : Operator}
    (cp : Chord θ (fun n => (F.pinned (rₐ n)).potentialAt j (b n+θ n • v) z)
      (fun n => (F.pinned (rᵦ n)).potentialAt j (b n) z) ((F.pinned r₀).potentialAt j w z) D) :
    Chord θ (fun n => Lens.triple ((ha n).contact hj hy) z)
      (fun n => Lens.triple ((hb n).contact hj hy) z)
      (Lens.triple (h.contact hj hy) z) (h.trend (-y) v D) := by
  have hp : Chord θ (fun n => Lens.principal ((ha n).stage j).ref)
      (fun n => Lens.principal ((hb n).stage j).ref)
      (Lens.principal (h.stage j).ref) (Lens.jet v.2.1) := by
    refine ⟨ch.ne,principal_tendsto h ha ch.fst j,principal_tendsto h hb ch.snd j,?_⟩
    refine (tendsto_const_nhds (x := Lens.jet v.2.1)).congr' ?_
    filter_upwards [ch.ne] with n hn
    ext f : 1
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      Lens.principal_apply,Lens.principal_apply,kinetic_shift (hb n) (ha n) j,
      Complex.coe_smul,inv_smul_smul₀ hn]
    rfl
  have hq : Chord θ (fun n => (matrixHeat (ha n).data.G (ha n).cube).halfHeat (-y))
      (fun n => (matrixHeat (hb n).data.G (hb n).cube).halfHeat (-y))
      ((matrixHeat h.data.G h.cube).halfHeat (-y)) (Lens.heatJet (-y) h.cube v.2.1) := by
    refine ⟨ch.ne,heat_tendsto h ha ch.fst _,heat_tendsto h hb ch.snd _,?_⟩
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    let d (n : ℕ) := dist (b n+θ n • v) w + dist (b n) w
    have hd : Tendsto d atTop (𝓝 0) := by
      simpa [d] using ((ch.fst.dist (tendsto_const_nhds (x := w))).add
        (ch.snd.dist (tendsto_const_nhds (x := w))))
    have he := hd.const_mul (256*‖kinetic v.2.1‖)
    rw [mul_zero] at he
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [ch.ne] with n hn
    exact Lens.heat_motion (-y) h.cube (ha n).cube (hb n).cube v.2.1 hn
      (add_nonneg dist_nonneg dist_nonneg)
      (fun i j => (joint_dist (ha n) h i j).trans (le_add_of_nonneg_right dist_nonneg))
      (fun i j => (joint_dist (hb n) h i j).trans (le_add_of_nonneg_left dist_nonneg))
      (affine (hb n) (ha n))
  have hr : Chord θ (fun n => ((ha n).stage j).V (restore W z))
      (fun n => ((hb n).stage j).V (restore W z))
      ((h.stage j).V (restore W z)) D := by
    simp_rw [h.potential,fun n => (ha n).potential j z,
      fun n => (hb n).potential j z] at cp
    exact cp
  exact hp.pair (hq.pair hr)


end ShapeGauges
end Critical.Shield.Method.Vary
end
