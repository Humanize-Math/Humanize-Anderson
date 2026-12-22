import Critical.TransitHeatLift
import Critical.TransitEndVacancy
import Critical.SpatialCrop

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatInsertInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
namespace Backheat
open Finset


variable {f g : UnitTorusL2} {x : UnitTorus} {R S E F : ℝ} {i j : ℕ}

theorem Confined.sub (hf : Confined x R f) (hg : Confined x R g) : Confined x R (f-g) := by
  filter_upwards [hf,hg,Lp.coeFn_sub f g] with y hy hy' he
  intro hd
  rw [he,Pi.sub_apply,hy hd,hy' hd,sub_zero]

theorem Confined.add (hf : Confined x R f) (hg : Confined x R g) : Confined x R (f+g) := by
  filter_upwards [hf,hg,Lp.coeFn_add f g] with y hy hy' he
  intro hd
  rw [he,Pi.add_apply,hy hd,hy' hd,add_zero]

theorem Confined.scale (hf : Confined x R f) (c : ℂ) : Confined x R (c • f) := by
  filter_upwards [hf,Lp.coeFn_smul c f] with y hy he
  intro hd
  rw [he,Pi.smul_apply,hy hd,smul_zero]

theorem CloseTo.mono (hf : CloseTo x R E f) (hr : R ≤ S) (he : E ≤ F) :
    CloseTo x S F f := by
  obtain ⟨u,hu,hu'⟩ := hf
  exact ⟨u,hu.mono hr,hu'.trans he⟩

theorem CloseTo.sub (hf : CloseTo x R E f) (hg : CloseTo x R F g) :
    CloseTo x R (E+F) (f-g) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  exact ⟨u-v,hu.sub hv,by rw [sub_sub_sub_comm]; exact (norm_sub_le _ _).trans (add_le_add hu' hv')⟩

theorem CloseTo.add (hf : CloseTo x R E f) (hg : CloseTo x R F g) :
    CloseTo x R (E+F) (f+g) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  exact ⟨u+v,hu.add hv,by rw [add_sub_add_comm]; exact (norm_add_le _ _).trans (add_le_add hu' hv')⟩

theorem CloseTo.nearby {T : UnitTorusOperator} (hg : CloseTo x R F (T g)) (he : ‖f-g‖ ≤ E)
    {D : ℝ} (hd : ‖T‖ ≤ D) : CloseTo x R (D*E + F) (T f) := by
  obtain ⟨u,hu,hu'⟩ := hg
  refine ⟨u,hu,?_⟩
  have hh := (T.le_opNorm _).trans (mul_le_mul hd he (norm_nonneg _) ((norm_nonneg _).trans hd))
  have hi := (norm_add_le _ _).trans (add_le_add hh hu')
  rwa [map_sub,sub_add_sub_cancel] at hi

open scoped ContinuousMap

theorem update_support {A : ℝ} (s : Gauge W φ m B A) (l : ℕ) (Q : C(UnitTorus,ℝ))
    (hf : Confined x R f) : Confined x (R+Real.sqrt (s.grid.t (l+1))/5) (s.update l Q f) := by
  let t := s.grid.t (l+1)
  have ht := s.grid.pos (l+1)
  have hn := s.rolling_good.2.1.1
  have hσ := div_pos ht (sq_pos_of_pos hn)
  let Φ := Sync.heat ht hn
  let G : C(UnitTorus,ℂ) := ⟨fun y => (Q y:ℂ),Complex.continuous_ofReal.comp Q.continuous⟩
  have he : Confined x (R+Real.sqrt t/10) (Screen.multiplication Q (Φ f)) := by
    filter_upwards [cut_support hσ ht hf,torusMultiplication_coe G (Φ f)] with y hy hg
    intro hd
    change torusMultiplication G (Φ f) y = 0
    rw [hg,show Φ f y = 0 from hy hd,mul_zero]
  change Confined _ _ (Screen.correction q.setup.M t Φ (Screen.multiplication Q) f)
  rw [Screen.correction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,show Φ.adjoint = Φ from Spatial.cropped_sym ht hn]
  exact ((cut_support hσ ht he).mono (by unfold t; linarith)).scale _

/-- Finite range of every masked increment between the two recorded levels.
The radii do not add, since the increments act in parallel on a fixed input. -/
theorem patch_support {A : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w) (z : ℕ → Ω) (hij : i ≤ j) (hj : j < s.grid.k) (hf : Confined x R f) :
    Confined x (R+Real.sqrt (s.grid.t (j+1))/5)
      ((s.potentialAt j w z-s.potentialAt i w z) f) := by
  have hstep : ∀ l, i ≤ l → l ≤ j → Confined x (R+Real.sqrt (s.grid.t (j+1))/5)
      ((s.potentialAt l w z-s.potentialAt i w z) f) := by
    intro l hl
    induction l,hl using Nat.le_induction with
    | base =>
      intro _
      rw [sub_self,ContinuousLinearMap.zero_apply]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with y hy
      exact fun _ => hy
    | succ l hl ih =>
      intro hu
      rw [h.evolve,add_sub_right_comm,ContinuousLinearMap.add_apply]
      exact (ih (Nat.le_of_succ_le hu)).add ((update_support s l _ hf).mono
        (add_le_add_left (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
          (s.grid.increasing (Nat.succ_le_succ (Nat.le_of_succ_le hu)) hj)) (by norm_num : (0:ℝ) ≤ 5)) R))
  exact hstep j hij le_rfl

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
