import Critical.TransitTangentTest
import Critical.TransitTangentHeat
import Critical.MeterTrack

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentChordInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable (h : s.Room w)

private theorem principal_tendsto (ha : ∀ n, s.Room (a n)) (ht : Tendsto a atTop (𝓝 w)) (j : ℕ) :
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
    ((ha n).matrix_dist h) (Lens.lift f)).trans_eq (by rw [Lens.lift_repr])

private theorem heat_tendsto (ha : ∀ n, s.Room (a n)) (ht : Tendsto a atTop (𝓝 w)) (t : ℝ) :
    Tendsto (fun n => (matrixHeat (ha n).data.G (ha n).cube).halfHeat t) atTop
      (𝓝 ((matrixHeat h.data.G h.cube).halfHeat t)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hd : Tendsto (fun n => 8*dist (a n) w) atTop (𝓝 0) := by
    simpa using (ht.dist (tendsto_const_nhds (x := w))).const_mul (8:ℝ)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    Lens.heat_change (ha n).cube h.cube dist_nonneg ((ha n).matrix_dist h) t) hd

private theorem affine (g : s.Room u) {ε : ℝ} (g' : s.Room (u+ε • v)) (k : Grid 4) :
    matrixSymbol g'.data.G k - matrixSymbol g.data.G k =
      ε*(matrixSymbol (G v.2.1) k - matrixSymbol 1 k) := by
  rw [Room.data,Room.data,(values _ _ g'.inside).2.2,(values _ _ g.inside).2.2]
  simp only [matrixSymbol,add_sub_add_left_eq_sub,matrixForm,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [G,Matrix.of_apply,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def Room.trend (h : s.Room w) (t : ℝ) (v : Input) (D : Operator) : Lens.Triple :=
  (Lens.jet v.2.1,Lens.heatJet t h.cube v.2.1,D)

theorem triple_chord (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (z : ℕ → Ω)
    (ha : ∀ n, s.Room (b n+θ n • v)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ (fun n => b n+θ n • v) b w v) {D : Operator}
    (cp : Chord θ (fun n => s.potentialAt j (b n+θ n • v) z)
      (fun n => s.potentialAt j (b n) z) (s.potentialAt j w z) D) :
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
      Lens.principal_apply,Lens.principal_apply,kineticJet_eq (hb n) (ha n) j,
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
      (fun i j => ((ha n).matrix_dist h i j).trans (le_add_of_nonneg_right dist_nonneg))
      (fun i j => ((hb n).matrix_dist h i j).trans (le_add_of_nonneg_left dist_nonneg))
      (affine (hb n) (ha n))
  have hr : Chord θ (fun n => ((ha n).stage j).V (restore W z))
      (fun n => ((hb n).stage j).V (restore W z))
      ((h.stage j).V (restore W z)) D := by
    simp_rw [h.potential,fun n => (ha n).potential j z,
      fun n => (hb n).potential j z] at cp
    exact cp
  exact hp.pair (hq.pair hr)

end Gauge
end Critical.Shield.Method.Vary
